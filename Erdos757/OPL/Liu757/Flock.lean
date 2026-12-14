module

public import OPL.Liu757.VertexLedger

@[expose] public section

/-!
# A common deletion argument for disjoint scored blocks
Intact blocks and defective ones, including shared external rows or
ends used by another block, need not be distinguished in this calculation.
Each contributes 18 to score plus incidences, 28 for the interior
points, and at least 4 buried edges.  A removal of up to four blocks
therefore has exactly the asserted cover-number drop.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E B F G A : Family α}
  {I J U V : Finset α} {x y : α}

structure Flock (O E A : Family α) : Prop extends Layout O E A where
  live : ∀ I ∈ A, 0 < credit E I

lemma Flock.scored (h : Flock O E A) (hi : I ∈ A) : Scored O E I :=
  ⟨h.fits _ hi,h.live _ hi⟩

lemma Scored.singleton (h : Scored O E I) : Flock O E {I} := ⟨h.1.singleton,by simpa using h.2⟩

lemma Scored.insert (h : Scored O E I) (ha : Flock O E A) (hd : Disjoint I (verts A)) :
    Flock O E (insert I A) := by
  have hk := h.1.singleton.union ha.toLayout (by simpa [verts] using hd)
  refine ⟨by simpa using hk,?_⟩
  intro J hj
  rcases Finset.mem_insert.mp hj with rfl|hj
  · exact h.2
  · exact ha.live J hj

lemma Scored.pair (h : Scored O E I) (h' : Scored O E J) (hd : Disjoint I J) :
    Flock O E {I,J} := h.insert h'.singleton (by simpa [verts] using hd)

lemma Flock.mono (h : Flock O E A) (hf : F ⊆ A) : Flock O E F :=
  ⟨h.toLayout.mono hf,fun I hi => h.live I (hf hi)⟩

theorem Fits.four (h : Fits O E I) : 4 ≤ (buried E I).card := by
  obtain ⟨b,hb,rfl⟩ := h.frame
  have hm : b.mid ⊆ buried E b.int := by
    intro e he
    refine mem_buried.mpr ⟨hb.sub (b.mid_sub he),?_⟩
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    exact Finset.image_subset_image (Finset.mem_filter.mp hf).2
  have hk := Finset.card_sdiff_add_card_eq_card (show Block.inner b.t ⊆ Block.base b.t from
    Finset.filter_subset ..)
  rw [(Block.leaves b.t).1, Block.six] at hk
  have hl := Finset.card_le_card hm
  rw [Frame.mid, Finset.card_image_of_injective _ (Finset.image_injective b.inj)] at hl
  omega

lemma Layout.buried (h : Layout O E A) (hc : Clean E) :
    4 * A.card ≤ (Liu757.buried E (verts A)).card := by
  have hd : (A : Set (Finset α)).PairwiseDisjoint (Liu757.buried E) :=
    fun _ hi _ hj hne => buried_disj hc (h.disj hi hj hne)
  have hs : A.biUnion (Liu757.buried E) ⊆ Liu757.buried E (verts A) :=
    Finset.biUnion_subset.mpr fun _ hi => buried_mono (subset_verts hi) _
  have hk := Finset.card_le_card hs
  rw [Finset.card_biUnion hd] at hk
  apply le_trans _ hk
  have hl := Finset.sum_le_sum (s := A) (fun I hi => (h.fits I hi).four)
  simpa [Nat.mul_comm] using hl

lemma Layout.v (h : Layout O E A) : (verts A).card = 7 * A.card := by
  rw [verts,Finset.card_biUnion h.disj]
  rw [Nat.mul_comm]
  exact Finset.sum_const_nat (fun _ hi => (h.fits _ hi).seven)

lemma Layout.ne (h : Layout O E A) (hn : A.Nonempty) : (verts A).Nonempty := by
  rw [←Finset.card_pos,h.v]
  exact Nat.mul_pos (by decide) (Finset.card_pos.mpr hn)

lemma Flock.position (h : Flock O E A) :
    score E A + (pos E (verts A)).card = 18 * A.card := by
  have hp : ∑ I ∈ A, (pos E I).card = (pos E (verts A)).card := pos_sum h.disj _
  rw [←hp,score,←Finset.sum_add_distrib,Nat.mul_comm]
  apply Finset.sum_const_nat
  intro I hi
  have hk := h.live I hi
  unfold credit at *
  omega

lemma Flock.ge (h : Flock O E A) (ha : Admiss O E) (hn : A.Nonempty) :
    4 * A.card + 2 ≤ (Inc E (verts A)).card := by
  have hp := pin_pos ha (verts A)
  have hk := h.position
  have hs : score E A ≤ A.card * 2 := by
    have hh := Finset.sum_le_sum (s := A) (fun I hi => (h.fits I hi).max_credit)
    simpa [score] using hh
  have hw := Finset.card_pos.mpr hn
  omega

lemma Flock.trios (h : Flock O E A) :
    ∃ T : Finset α, T.card ≤ 3 * A.card ∧ IsTransversal (Inc E (verts A)) T := by
  classical
  have hf : ∀ I : Finset α, ∃ T : Finset α, I ∈ A →
      T.card = 3 ∧ IsTransversal (Inc E I) T := by
    intro I
    by_cases hi : I ∈ A
    · have hl := h.live _ hi
      obtain ⟨b,hb,rfl⟩ := (h.fits _ hi).frame
      obtain ⟨U,_,hc,ht⟩ := hb.trio hl
      exact ⟨_,fun _ => ⟨hc,ht⟩⟩
    exact ⟨∅,fun he => False.elim (hi he)⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice hf
  refine ⟨A.biUnion f,Finset.card_biUnion_le.trans_eq ?_,?_⟩
  · rw [Nat.mul_comm]
    exact Finset.sum_const_nat (fun _ hi => (hf _ hi).1)
  · intro e he
    obtain ⟨he,hn⟩ := mem_inc.mp he
    obtain ⟨x,hxe,hx⟩ := Finset.not_disjoint_iff.mp hn
    obtain ⟨I,hi,hxi⟩ := mem_verts.mp hx
    exact enlarge (hf I hi).2 (Finset.subset_biUnion_of_mem f hi) e
      (mem_inc.mpr ⟨he,Finset.not_disjoint_iff.mpr ⟨x,hxe,hxi⟩⟩)

lemma Flock.bound (h : Flock O E A) (hc : Clean E) :
    τ E ≤ τ (del E (verts A)) + 3 * A.card := by
  obtain ⟨T,hs,ht⟩ := h.trios
  have hk : Strip E (verts A) T := fun e he hd => ht e (mem_inc.mpr ⟨he,hd⟩)
  exact (hk.tau hc).trans (Nat.add_le_add_left hs _)

/-- Uniform ledger after deleting the interiors and an arbitrary
disjoint exterior set V of vertices. -/
theorem Challenge.flock_plus (h : Challenge O E) (ha : Flock O E A) (hn : A.Nonempty)
    (hv : V ⊆ verts E) (hd : Disjoint (verts A) V) :
    excess O E + 50 * A.card + (pos E V).card + 4 * V.card + 2 ≤
      18 * ((τ E : ℤ) - τ (del (del E (verts A)) V)) := by
  have hsub := Finset.subset_union_left (s₁ := verts A) (s₂ := V)
  have hu := Finset.union_subset ha.sub hv
  have hef := (ha.buried h.piece.clean).trans (Finset.card_le_card (buried_mono hsub E))
  have hgi := (ha.ge h.admiss hn).trans (Finset.card_le_card (inc_mono E hsub))
  have hc := h.pin hu ((ha.ne hn).mono hsub) ha.toLayout hsub hef hgi
  rw [Finset.card_union_of_disjoint hd,pos_vertices,
    Finset.card_union_of_disjoint (pos_vert_disj hd _ _),ha.v] at hc
  rw [del_del]
  have hk := ha.position
  omega

theorem Challenge.flock_bill (h : Challenge O E) (ha : Flock O E A) (hn : A.Nonempty) :
    excess O E + 50 * A.card + 2 ≤
      18 * ((τ E : ℤ) - τ (del E (verts A))) := by
  have hc := h.pin ha.sub (ha.ne hn) ha.toLayout (Finset.Subset.refl _)
    (ha.buried h.piece.clean) (ha.ge h.admiss hn)
  rw [ha.v] at hc
  have hk := ha.position
  omega

theorem Challenge.scored_bound (h : Challenge O E) (hs : Scored O E I) :
    excess O E ≤ 2 := by
  have hh := h.flock_bill hs.singleton (Finset.singleton_nonempty _)
  have hk := hs.singleton.bound h.piece.clean
  rw [Finset.card_singleton] at hh hk
  omega

theorem Challenge.live_bound (h : Challenge O E) (hl : 0 < L O E) : Alternative O E := by
  obtain ⟨I,hi⟩ := live_iff.mp hl
  exact .inl (h.scored_bound hi)

theorem Challenge.drop (h : Challenge O E) (ha : Flock O E A) (hn : A.Nonempty)
    (hk : A.card ≤ 4) (hh : 0 ≤ excess O E) :
    τ E = τ (del E (verts A)) + 3 * A.card := by
  have hb := h.flock_bill ha hn
  have hu := ha.bound h.piece.clean
  omega

theorem Challenge.ask_outside (h : Challenge O E) (ha : Flock O E A) (hn : A.Nonempty)
    (hx : x ∈ verts E) (hx' : x ∉ verts A)
    (hk : 4 * A.card < excess O E + (deg E x : ℤ) + 6) :
    Available (del E (verts A)) x := by
  by_contra hh
  have hd : Disjoint (verts A) {x} := by simpa
  have ha' := h.flock_plus ha hn (Finset.singleton_subset_iff.mpr hx) hd
  rw [pos_singleton, Finset.card_singleton, unavailable
    (h.piece.clean.mono (del_subset ..)) hh] at ha'
  have hb := ha.bound h.piece.clean
  omega

end Liu757

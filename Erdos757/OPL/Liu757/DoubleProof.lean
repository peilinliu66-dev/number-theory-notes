module

public import OPL.Liu757.Crossing

@[expose] public section

/-!
# The two-prescription assertion, including the shared extra edge
This closes the first part of Proposition 4 in a minimal counterexample.
The joined-pivot argument includes intersecting nonidentical demands;
no assumption of disjoint exterior sets is used.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


variable {a b : Frame α} {i j : α}

lemma Frame.Extra.hard (he : a.Extra E e x) (ha : a.On O E) (h : Piece E)
    (h₁ : credit E a.int = 1) (hi : i ∈ a.int) (hi' : ¬a.Easy i x) : i ∈ a.uni :=
  ((a.pair hi he.inside).resolve_left hi').1.resolve_right (ha.extra_forbidden h h₁ he).2

lemma Frame.Extra.shared_inc (he : a.Extra E e x) (hf : b.Extra E e y) :
    Inc E (a.int ∪ b.int) = Inc E a.int ∪ b.rows := by
  rw [inc_union,he.row,hf.row]
  ext g
  simp only [Finset.mem_insert,Finset.mem_union]
  tauto

lemma Challenge.shared_easy (h : Challenge O E) (h0 : 0 ≤ excess O E)
    (ha : Scored O E a.int) (hb : Scored O E b.int) (hd : Disjoint a.int b.int)
    (he : a.Extra E e x) (hf : b.Extra E e y)
    (hi : a.Easy i x) (hj : j ∈ b.int) : Compatible E i j := by
  obtain ⟨T,ht⟩ := (h.piece.clean.mono (del_subset E (a.int ∪ b.int))).opt
  have hp := (he.easy hi T).union (b.pay hj T)
  rw [←he.shared_inc hf] at hp
  exact hp.finish_two ht (h.double_drop h0 ha hb hd)

/-- In the difficult shared-row case a saving on the common row
allows the first block to be completed at cost two. Complete that
row itself at cost one. The second block is replaced for no more
than the number of points spent in it by the saving. -/
lemma Frame.On.shared_hard (ha : a.On O E) (hb : b.On O E)
    (h : Piece E) (h₁ : credit E a.int = 1)
    (hd : Disjoint a.int b.int) (he : a.Extra E e x) (hf : b.Extra E e y)
    (hi : i ∈ a.uni) (hj : j ∈ b.uni) (hj' : j ∈ b.int) : Compatible E i j := by
  obtain ⟨T,ht,hs,_⟩ := ha.save_extra h h₁ he
  have hcover := shrink (ht.1.mono (del_subset (del E a.int) b.int))
  rw [del_del] at hcover
  have hsub : a.ext ⊆ T \ b.int := by
    have hd' := hf.end_away ha hd he.out
    exact fun _ hx => Finset.mem_sdiff.mpr ⟨hs hx,Finset.disjoint_left.mp hd' hx⟩
  have hpa : Pay (Inc E a.int) (T \ b.int) {i} 3 := by
    rw [he.row]
    exact (a.short hi hsub).buy ⟨_,he.in_edge⟩
  have hpb : Pay b.rows (T \ b.int) {j} (T ∩ b.int).card := by
    by_cases hc : (T ∩ b.int).card ≤ 2
    · have ht' := ht.1.mono (he.rows_del hb hd.symm hf.out)
      have h₁ := b.forces ht' hc
      have h₂ := b.mid_lower (ht'.mono b.mid_sub)
      have hsub' : b.ext ⊆ T \ b.int := fun _ hx =>
        Finset.mem_sdiff.mpr ⟨h₁ hx,Finset.disjoint_left.mp b.disj hx⟩
      exact (b.short hj hsub').stretch (Finset.Subset.refl _) h₂
    exact (b.pay hj' _).stretch (Finset.Subset.refl _) (by omega)
  have hp := hpa.union hpb
  rw [←he.shared_inc hf,Finset.singleton_union] at hp
  apply ask_pair.mp
  apply hp.finish_le hcover
  have hk := ha.drop (by omega) h
  have hs' := Finset.card_sdiff_add_card_inter T b.int
  rw [ht.2] at hs'
  omega

theorem Challenge.defective_two (h : Challenge O E) (h0 : 0 ≤ excess O E)
    (hA : Defect O E I) (hB : Defect O E W) (hd : Disjoint I W)
    (hi : i ∈ I) (hj : j ∈ W) : Compatible E i j := by
  obtain ⟨a,ha,rfl⟩ := hA.1.frame
  obtain ⟨b,hb,rfl⟩ := hB.1.frame
  obtain ⟨e,x,he⟩ := ha.defect hA.2
  obtain ⟨f,y,hf⟩ := hb.defect hB.2
  by_cases heq : e = f
  · subst f
    by_cases hl : a.Easy i x
    · exact h.shared_easy h0 hA.scored hB.scored hd he hf hl hj
    by_cases hr : b.Easy j y
    · exact (h.shared_easy h0 hB.scored hA.scored hd.symm hf he hr hi).symm
    exact ha.shared_hard hb h.piece hA.2 hd he hf
      (he.hard ha h.piece hA.2 hi hl) (hf.hard hb h.piece hB.2 hj hr) hj
  rcases he.or_row hf heq with hea|hea <;> rcases hf.or_row he (Ne.symm heq) with hfb|hfb
  · exact h.apart h0 hA.scored hB.scored ⟨hd,he,hf,hea,hfb⟩ hi hj
  · exact (h.one_cross h0 hB.scored hA.scored hd.symm hf he hfb hea hj hi).symm
  · exact h.one_cross h0 hA.scored hB.scored hd he hf hea hfb hi hj
  · exact False.elim (ha.no_two_cycle hb h.piece hA.2 hB.2 hd he hf hea hfb)

theorem Challenge.prescribe_two (h : Challenge O E) (h0 : 0 ≤ excess O E) :
    TwoRequests O E where
  intact _ ha _ hx _ hy := h.intact_two h0 ha hx hy
  defective _ _ ha hb hd _ hx _ hy := h.defective_two h0 ha hb hd hx hy

end Liu757

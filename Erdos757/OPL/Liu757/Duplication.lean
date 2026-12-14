module

public import OPL.Liu757.Flow

@[expose] public section

/-!
# Counting repeated exterior positions without path case splits
The initial extra row and an immediate successor have disjoint
exterior parts. Every other successor can cost at most one repetition.
This even handles three starting contacts on the same row.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a : Frame α} {u v i : α} {c : Finset α → Switch α} {p : Finset α → α}


noncomputable def losses (E A : Family α) (c : Finset α → Switch α)
    (e : Finset α) : ℕ := e.card - (fruit E A c e).card

lemma Circuit.leg_cap (h : Circuit O E A c p) (hi : I ∈ A)
    (hd : Disjoint V (verts A)) : (c I).leg ∩ V ⊆ {(c I).tip} := by
  rw [←(h.wire _ hi).leg_out]
  intro x hx
  obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_sdiff.mpr ⟨hx,fun hx => Finset.disjoint_left.mp hd hx' (subset_verts hi hx)⟩

lemma Circuit.bud_cap (h : Circuit O E A c p) (hs : F ⊆ bud E A c e)
    (hd : Disjoint V (verts A)) : (pos F V).card ≤ F.card := by
  rw [pos_left]
  have hh : ∀ f ∈ F, (f ∩ V).card ≤ 1 := by
    intro f hf
    obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp (h.bud_leads (hs hf))
    exact (Finset.card_le_card (h.leg_cap hi hd)).trans_eq (Finset.card_singleton _)
  simpa using Finset.sum_le_sum hh

lemma Circuit.trim (h : Circuit O E A c p) (hp : Piece E) (he : e ∈ roots E A c) :
    1 + losses E A c e ≤ (bud E A c e).card := by
  obtain ⟨I,hi,hc,hs⟩ := h.start he
  subst e
  let f := fruit E A c (c I).src
  let B := bud E A c (c I).src
  have hv := h.wire _ hi
  have hd := (hv.live.extra_forbidden hp (by rw [hv.key];exact hc) (hv.fault hc)).1
  have hb : (c I).leg ∈ B := h.sprout he hi hc (stalk_root he)
  have hf : Disjoint f (verts A) := Finset.sdiff_disjoint
  have hm : Disjoint ((c I).leg ∩ f) ((c I).src ∩ f) :=
    hd.mono ((h.leg_cap hi hf).trans (Finset.singleton_subset_iff.mpr hv.tip_end))
      Finset.inter_subset_left
  have hl := Finset.card_le_card (Finset.union_subset (s:=(c I).leg ∩ f) (t:=(c I).src ∩ f)
    Finset.inter_subset_right Finset.inter_subset_right)
  rw [Finset.card_union_of_disjoint hm] at hl
  have hw := h.flow he
  change (pos (stalk E A c (c I).src) f).card = (c I).src.card at hw
  rw [←stalk_eq he,insert_count (by simp [bud])] at hw
  have hw' := insert_count (Finset.notMem_erase (c I).leg B) f
  rw [Finset.insert_erase hb] at hw'
  have hu := h.bud_cap (Finset.erase_subset (c I).leg B) hf
  have hx := Finset.card_erase_add_one hb
  change 1 + ((c I).src.card - f.card) ≤ B.card
  change ((c I).src ∩ f).card + (pos B f).card = (c I).src.card at hw
  omega

lemma Circuit.simple (h : Circuit O E A c p) (hp : Piece E) (he : e ∈ roots E A c)
    (hb : (bud E A c e).card = 1) :
    ∃ I ∈ A, credit E I = 1 ∧ (c I).src = e ∧
      fruit E A c e = insert (c I).tip (e.erase (c I).pt) := by
  obtain ⟨I,hi,hc,hs⟩ := h.start he
  subst e
  have hv := h.wire _ hi
  have ht := h.trim hp he
  have hh := hv.fault hc
  refine ⟨I,hi,hc,rfl,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro z hz
    have hx := Finset.disjoint_left.mp (show Disjoint (fruit E A c (c I).src) (verts A)
      from Finset.sdiff_disjoint) hz
    obtain ⟨g,hg,hzg⟩ := mem_verts.mp (Finset.mem_sdiff.mp hz).1
    by_cases heq : g = (c I).src
    · subst g
      have hmem : (c I).pt ∈ I := by simpa only [hv.key] using hh.inside
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hx
        (subset_verts hi (h ▸ hmem)),hzg⟩)
    have ht := Finset.card_le_one.mp hb.le _ (Finset.mem_erase.mpr ⟨heq,hg⟩) _
      (h.sprout he hi hc (stalk_root he))
    rw [ht] at hzg
    have hf := h.leg_cap hi (show Disjoint (fruit E A c (c I).src) (verts A) from
      Finset.sdiff_disjoint) (Finset.mem_inter.mpr ⟨hzg,hz⟩)
    exact Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp hf))
  have hx := Finset.card_erase_add_one hh.in_edge
  have hy := Finset.card_insert_le (c I).tip ((c I).src.erase (c I).pt)
  unfold losses at ht
  omega

lemma Circuit.bud_disjoint (h : Circuit O E A c p) :
    (roots E A c : Set (Finset α)).PairwiseDisjoint (bud E A c) := by
  intro e he f hf hn
  exact (h.bundles he hf hn).mono (Finset.erase_subset ..) (Finset.erase_subset ..)

lemma Circuit.restock (h : Circuit O E A c p) :
    (∑ e ∈ roots E A c, (bud E A c e).card) ≤ A.card := by
  rw [←Finset.card_biUnion h.bud_disjoint]
  exact (Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => h.bud_leads))).trans h.lead_size

lemma Circuit.budget_loss (h : Circuit O E A c p) (hp : Piece E) :
    (roots E A c).card + (∑ e ∈ roots E A c, losses E A c e) ≤ A.card := by
  have ht := (Finset.sum_le_sum (s:=roots E A c) (fun _ he => h.trim hp he)).trans h.restock
  simpa [Finset.sum_add_distrib] using ht

end Liu757

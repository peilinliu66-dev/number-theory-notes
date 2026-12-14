module

public import OPL.Liu757.NoWhole

@[expose] public section

/-!
# Exterior rank (no generic coefficients are needed)
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


/-- A rank witness is a family of ordinary rows including all rows
that may be adjoined at zero net charge. -/
def rankBill (S : Finset α) (D : Family α) : ℤ :=
  ((S ∪ verts D).card : ℤ) - D.card

def railRank (B : Family α) (S : Finset α) : ℤ :=
  (B.powerset.image (rankBill S)).min' ⟨rankBill S ∅,
    Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr (Finset.empty_subset _))⟩

structure SpanWitness (B : Family α) (S : Finset α) (D : Family α) : Prop where
  sub : D ⊆ B
  value : railRank B S = rankBill S D
  maximal : ∀ F ⊆ B, railRank B S = rankBill S F → D.card ≥ F.card

lemma rail_le (hs : D ⊆ B) (I : Finset α) : railRank B I ≤ rankBill I D :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr hs))

lemma rail_exists (B : Family α) (I : Finset α) : ∃ D, SpanWitness B I D := by
  obtain ⟨D,hd,hm⟩ := Finset.mem_image.mp (show railRank B I ∈ B.powerset.image (rankBill I) from
    Finset.min'_mem _ _)
  let F := B.powerset.filter (fun D => railRank B I = rankBill I D)
  obtain ⟨A,ha,hmax⟩ := Finset.exists_max_image F Finset.card
    ⟨D,Finset.mem_filter.mpr ⟨hd,hm.symm⟩⟩
  obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
  exact ⟨A,Finset.mem_powerset.mp ha,he,fun _ hs hk =>
    hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hk⟩)⟩

lemma rail_mono (B : Family α) (hs : U ⊆ V) : railRank B U ≤ railRank B V := by
  obtain ⟨D,hd⟩ := rail_exists B V
  rw [hd.value]
  refine (rail_le hd.sub U).trans ?_
  unfold rankBill
  have := Finset.card_le_card (Finset.union_subset_union hs (Finset.Subset.refl (verts D)))
  omega

lemma rail_small (B : Family α) (I : Finset α) : railRank B I ≤ I.card := by
  simpa [rankBill,verts] using rail_le (Finset.empty_subset B) I

lemma rail_floor (h : InQ B) (hu : 2 ≤ U.card) : 2 ≤ railRank B U := by
  obtain ⟨D,hd⟩ := rail_exists B U
  rw [hd.value,rankBill]
  rcases D.eq_empty_or_nonempty with rfl|hn
  · simpa [verts] using hu
  have := (h.gap D hd.sub hn).trans (Finset.card_le_card
    (Finset.subset_union_right : verts D ⊆ U ∪ verts D))
  omega

lemma rail_pair (h : InQ B) (hu : U.card = 2) : railRank B U = 2 := by
  have := rail_floor h hu.ge
  have := rail_small B U
  omega

lemma rail_submod (B : Family α) (U V : Finset α) :
    railRank B (U ∪ V) + railRank B (U ∩ V) ≤ railRank B U + railRank B V := by
  obtain ⟨D,hd⟩ := rail_exists B U
  obtain ⟨F,hf⟩ := rail_exists B V
  have h₁ := rail_le (Finset.union_subset hd.sub hf.sub) (U ∪ V)
  have h₂ := rail_le (Finset.inter_subset_left.trans hd.sub : D ∩ F ⊆ B) (U ∩ V)
  have he : U ∪ V ∪ verts (D ∪ F) = (U ∪ verts D) ∪ (V ∪ verts F) := by
    rw [verts_union];ac_rfl
  have hs : (U ∩ V) ∪ verts (D ∩ F) ⊆ (U ∪ verts D) ∩ (V ∪ verts F) :=
    Finset.subset_inter
      (Finset.union_subset_union Finset.inter_subset_left (verts_mono Finset.inter_subset_left))
      (Finset.union_subset_union Finset.inter_subset_right (verts_mono Finset.inter_subset_right))
  rw [hd.value,hf.value]
  unfold rankBill at *
  rw [he] at h₁
  have hc := Finset.card_le_card hs
  have h₃ := Finset.card_union_add_card_inter (U ∪ verts D) (V ∪ verts F)
  have h₄ := Finset.card_union_add_card_inter D F
  omega

lemma SpanWitness.engulf (h : SpanWitness B U D) (hs : F ⊆ B)
    (hc : (verts F \ (U ∪ verts D)).card ≤ (F \ D).card) : F ⊆ D := by
  have hm := rail_le (Finset.union_subset h.sub hs) U
  have hb : rankBill U (D ∪ F) ≤ rankBill U D := by
    unfold rankBill
    rw [verts_union,← Finset.union_assoc]
    have hj (I J : Finset α) : (I ∪ J).card = I.card + (J \ I).card := by
      have h₁ := Finset.card_union_add_card_inter J I
      have h₂ := Finset.card_sdiff_add_card_inter J I
      rw [Finset.union_comm] at h₁
      omega
    have ht := Finset.card_union_add_card_inter F D
    rw [Finset.union_comm] at ht
    have := Finset.card_sdiff_add_card_inter F D
    rw [hj]
    omega
  have ha := h.maximal _ (Finset.union_subset h.sub hs) (le_antisymm hm (hb.trans_eq h.value.symm))
  exact Finset.union_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.subset_union_left ha).symm
end Liu757

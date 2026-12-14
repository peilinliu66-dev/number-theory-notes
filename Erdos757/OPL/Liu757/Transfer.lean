module

public import OPL.Liu757.Prescription

@[expose] public section

/-!
# Score transfer and unused contacts
The integer idle is i_B - d_B in the notation of Liu §2.  A direct
incidence argument avoids making arbitrary choices of charged contacts:
outside the selected interiors every contact is unused, and each
interior in a zero-idle piece can have at most its credit of contacts.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E B F G A : Family α}
  {I : Finset α} {P : Collection α}

lemma credit_lift (hs : F ⊆ E) (I : Finset α) :
    credit E I + (pos (E \ F) I).card ≥ credit F I := by
  have := pos_diff hs I
  unfold credit
  omega

lemma Layout.lift_cost (h : Layout O F A) (hs : F ⊆ E) :
    score F A ≤ score E A + (pos (E \ F) (verts A)).card := by
  have hp : ∑ I ∈ A, (pos (E \ F) I).card = (pos (E \ F) (verts A)).card :=
    pos_sum h.disj _
  unfold score
  rw [←hp, ←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun I _ => credit_lift hs I)

lemma score_add {A' : Family α} (E : Family α) (h : Disjoint A A') :
    score E (A ∪ A') = score E A + score E A' := Finset.sum_union h

lemma score_sub (hs : F ⊆ E) (A : Family α) : score E A ≤ score F A := by
  apply Finset.sum_le_sum
  intro I _
  have := pos_diff hs I
  unfold credit
  omega

noncomputable def idle (O E B : Family α) : ℕ :=
  (ports E B).card + score E (layout O B) - L O B

lemma idle_account (hs : B ⊆ E) (O : Family α) :
    idle O E B + L O B = (ports E B).card + score E (layout O B) := by
  have hk := (chosen O B).1
  have h₁ := hk.lift_cost hs
  have h₂ := Finset.card_le_card (pos_mono (Finset.Subset.refl (E \ B)) hk.sub)
  unfold idle L ports
  omega

lemma idle_le (hs : B ⊆ E) (O : Family α) : idle O E B ≤ (ports E B).card := by
  have hh := score_sub hs (layout O B)
  unfold idle L
  omega

lemma idle_outside (hs : B ⊆ E) (O : Family α) :
    (ports E B \ pos (E \ B) (verts (layout O B))).card ≤ idle O E B := by
  have h := (chosen O B).1
  have h₁ := h.lift_cost hs
  have h₂ := Finset.card_sdiff_add_card_eq_card
    (show pos (E \ B) (verts (layout O B)) ⊆ ports E B from
      pos_mono (Finset.Subset.refl _) h.sub)
  unfold idle L
  omega

lemma idle_inside (hs : B ⊆ E) (hz : idle O E B = 0) {p : Finset α × α}
    (hp : p ∈ ports E B) : ∃ I ∈ layout O B, p.2 ∈ I := by
  apply mem_verts.mp
  by_contra hn
  have h₁ := idle_outside hs O
  have h₂ := Finset.card_pos.mpr (show
    (ports E B \ pos (E \ B) (verts (layout O B))).Nonempty from
      ⟨p,Finset.mem_sdiff.mpr ⟨hp,fun h => hn (mem_pos.mp h).2.1⟩⟩)
  omega

lemma idle_either (hs : B ⊆ E) (hz : idle O E B ≤ 1) {p q : Finset α × α}
    (hp : p ∈ ports E B) (hq : q ∈ ports E B) (hne : p ≠ q) :
    (∃ I ∈ layout O B, p.2 ∈ I) ∨ (∃ J ∈ layout O B, q.2 ∈ J) := by
  rw [←mem_verts,←mem_verts]
  by_contra! hn
  have ht := Finset.card_le_one.mp ((idle_outside hs O).trans hz)
  exact hne (ht p (Finset.mem_sdiff.mpr ⟨hp,fun h => hn.1 (mem_pos.mp h).2.1⟩)
    q (Finset.mem_sdiff.mpr ⟨hq,fun h => hn.2 (mem_pos.mp h).2.1⟩))

lemma idle_local (hs : B ⊆ E) (hi : I ∈ layout O B) :
    (pos (E \ B) I).card ≤ credit B I + idle O E B := by
  let R := (layout O B).erase I
  have hd : Disjoint I (verts R) := by
    apply Finset.disjoint_left.mpr
    intro x hx hr
    obtain ⟨J,hj,hxj⟩ := mem_verts.mp hr
    obtain ⟨hji,hj'⟩ := Finset.mem_erase.mp hj
    exact Finset.disjoint_left.mp ((chosen O B).1.disj hi hj' hji.symm) hx hxj
  have hR : Layout O B R := (chosen O B).1.mono (Finset.erase_subset ..)
  have hport :
      pos (E \ B) I ∪ pos (E \ B) (verts R) ⊆ ports E B :=
    Finset.union_subset (pos_mono (Finset.Subset.refl _) (chosen_scored hi).1.sub)
      (pos_mono (Finset.Subset.refl _) hR.sub)
  have hport' := Finset.card_le_card hport
  rw [Finset.card_union_of_disjoint (pos_vert_disj hd _ _)] at hport'
  have hsum : ∀ F, score F R + credit F I = score F (layout O B) :=
    fun F => Finset.sum_erase_add _ _ hi
  have h₁ := hsum B
  have h₂ := hsum E
  have h₃ := hR.lift_cost hs
  have h₄ := idle_account hs O
  unfold L at h₄
  omega

noncomputable def merged (O : Family α) (P : Collection α) : Family α :=
  P.biUnion (layout O)

lemma Packing.merged_sub (h : Packing P) (O : Family α) :
    verts (merged O P) ⊆ verts (total P) := by
  intro x hx
  obtain ⟨I,hi,hx'⟩ := mem_verts.mp hx
  obtain ⟨B,hB,hi'⟩ := Finset.mem_biUnion.mp hi
  exact verts_mono (sub_total hB) ((chosen_scored hi').1.sub hx')

lemma Packing.merged_layout (h : Packing P) (hi : Inside E P) (O : Family α) :
    Layout O E (merged O P) := by
  constructor
  · intro I hI
    obtain ⟨B,hb,hi'⟩ := Finset.mem_biUnion.mp hI
    exact (chosen_scored hi').1.mono
      (Finset.inter_subset_inter (hi _ hb).1 (Finset.Subset.refl _))
  · intro I hI J hJ hne
    obtain ⟨B,hb,hi'⟩ := Finset.mem_biUnion.mp hI
    obtain ⟨C,hc,hj'⟩ := Finset.mem_biUnion.mp hJ
    by_cases heq : B = C
    · subst C; exact (chosen O B).1.disj hi' hj' hne
    exact (h.disj hb hc heq).mono (chosen_scored hi').1.sub (chosen_scored hj').1.sub

lemma Packing.merged_score (h : Packing P) (O E : Family α) :
    score E (merged O P) = ∑ B ∈ P, score E (layout O B) := by
  apply Finset.sum_biUnion
  intro B hb C hc hne
  apply Finset.disjoint_left.mpr
  intro I hi hj
  have h₁ := (chosen_scored hi).1
  have h₂ := (chosen_scored hj).1
  obtain ⟨x,hx⟩ := h₁.nonempty
  exact Finset.disjoint_left.mp (h.disj hb hc hne) (h₁.sub hx) (h₂.sub hx)

lemma Packing.score_le (h : Packing P) (hi : Inside E P)
    (ha : Layout O E A) (hd : Disjoint (verts A) (verts (total P))) :
    score E A + ∑ B ∈ P, score E (layout O B) ≤ L O E := by
  have h₁ := h.merged_layout hi O
  have h₂ := hd.mono_right (h.merged_sub O)
  rw [←h.merged_score, ←score_add _ (ha.hits h₁ h₂)]
  exact (ha.union h₁ h₂).le

end Liu757

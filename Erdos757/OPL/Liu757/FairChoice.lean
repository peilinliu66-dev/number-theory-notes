module

public import OPL.Liu757.Sonar

@[expose] public section

/-!
# Choosing the omitted column by submodularity and the disjoint bridge bound
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace Circle
variable (h : Circle B U V W T I Z)
include h

lemma firm (ha : ¬ FairChoice B U V W T I Z) : 2 < railRank B (U ∪ V) :=
  not_le.mp fun hh => ha (.inl (h.contracted hh))

lemma high (ha : ¬ FairChoice B U V W T I Z) (hr : 4 ≤ railRank B (V ∪ I))
    (h₁ : 4 ≤ railRank B (V ∪ T)) (h₂ : 4 ≤ railRank B (Z ∪ V))
    (h₃ : 4 ≤ railRank B (U ∪ I)) (h₄ : 4 ≤ railRank B (W ∪ I)) : False := by
  have ha₁ := mt FairChoice.rot ha
  have ha₂ := mt FairChoice.rot ha₁
  have ha₃ := mt FairChoice.rot ha₂
  have ha₄ := mt FairChoice.rot ha₃
  exact (mt FairChoice.rot ha₄) (.inl ⟨hr,
    Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨(rail_apart h.ok h.t5 h.t1 h₂).symm,h.d0.symm⟩,
      h.d1⟩,rail_apart h.ok h.t1 h.t3 h₁⟩,
    Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨h.d4,(rail_apart h.ok h.t0 h.t4 h₃).symm⟩,
      (rail_apart h.ok h.t2 h.t4 h₄).symm⟩,h.d3.symm⟩,
    h.firm ha,h.step.firm ha₁,h.step.step.firm ha₂,h.step.step.step.firm ha₃,
    h.step.step.step.step.firm ha₄⟩)

lemma protect (ha : ¬ FairChoice B U V W T I Z) :
    7 ≤ railRank B (U ∪ W) + railRank B (V ∪ T) := by
  have h₁ := h.step.firm (mt FairChoice.rot ha)
  have h₂ := rail_both B (show U ∪ V ∪ W ∪ T ⊆ (U ∪ V ∪ W) ∪ (V ∪ W ∪ T) from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
    (show V ∪ W ⊆ U ∪ V ∪ W from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto)) (show V ∪ W ⊆ V ∪ W ∪ T from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
  have := h.four;have := h.near;have := h.step.near
  omega

lemma far (ha : ¬ FairChoice B U V W T I Z) : 4 ≤ railRank B (U ∪ W) := by
  by_contra! hu
  have hlu : railRank B (U ∪ W) ≤ 3 := by omega
  have ht := h.protect ha
  have hz := h.step.step.step.step.step.protect
    (mt FairChoice.rot (mt FairChoice.rot (mt FairChoice.rot (mt FairChoice.rot (mt FairChoice.rot ha)))))
  obtain ⟨h₃,h₄⟩ := h.stride hlu
  have hm := rail_both B
    (show U ∪ W ∪ I ⊆ (U ∪ V ∪ W) ∪ (V ∪ I) from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
    (show V ⊆ U ∪ V ∪ W from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto)) (show V ⊆ V ∪ I from Finset.subset_union_left)
  rw [rail_pair h.ok h.t1] at hm
  have := h.triangle
  have := h.near
  exact h.high ha (by omega) (by omega) (by omega) h₃ h₄

lemma central (ha : ¬ FairChoice B U V W T I Z) : railRank B (V ∪ I) ≤ 3 := by
  by_contra! hg
  have ha₁ := mt FairChoice.rot ha
  have ha₂ := mt FairChoice.rot ha₁
  have ha₃ := mt FairChoice.rot ha₂
  have ha₄ := mt FairChoice.rot ha₃
  have ha₅ := mt FairChoice.rot ha₄
  exact h.high ha (by omega) (h.step.far ha₁) (h.step.step.step.step.step.far ha₅)
    (by rw [Finset.union_comm];exact h.step.step.step.step.far ha₄) (h.step.step.far ha₂)

theorem choose : FairChoice B U V W T I Z := by
  by_contra ha
  have ha₁ := mt FairChoice.rot ha
  have ha₂ := mt FairChoice.rot ha₁
  have ha₃ := mt FairChoice.rot ha₂
  have ha₄ := mt FairChoice.rot ha₃
  have ha₅ := mt FairChoice.rot ha₄
  have hm := h.separated (h.firm ha) (h.step.step.step.firm ha₃) h.chord
  have := h.central ha
  have := h.step.step.step.step.step.central ha₅
  omega

end Circle
end Liu757

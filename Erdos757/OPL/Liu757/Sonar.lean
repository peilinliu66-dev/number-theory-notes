module

public import OPL.Liu757.Circle

@[expose] public section

/-!
# Any one contracted edge leaves an independent and isolated opposite column
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


lemma rail_min (B : Family α) (U : Finset α) : 0 ≤ railRank B U ∨ ¬ InQ B := by
  by_cases hs : InQ B
  · left
    obtain ⟨D,hD⟩ := rail_exists B U
    rw [hD.value,rankBill]
    rcases D.eq_empty_or_nonempty with rfl|hh
    · simp
    have := (hs.gap _ hD.sub hh).trans (Finset.card_le_card
      (show verts D ⊆ U ∪ verts D from Finset.subset_union_right))
    omega
  exact .inr hs

lemma rail_plus (hq : InQ B) (hu : T ⊆ U ∪ V) :
    railRank B T ≤ railRank B U + railRank B V := by
  have := (rail_min B (U ∩ V)).resolve_right (not_not.mpr hq)
  have := rail_submod B U V
  have := rail_mono B hu;omega

lemma rail_apart (hq : InQ B) (hu : U.card = 2) (hv : V.card = 2)
    (ht : 4 ≤ railRank B (U ∪ V)) : Disjoint U V := by
  by_contra hn
  have := rail_across hq hu hv hn
  omega

lemma rail_side (_hq : InQ B) (h : Wave B U V) (_hi : W.card = 2)
    (hc : railRank B (U ∪ W) ≤ 2) (hr : 2 < railRank B (U ∪ V)) :
    Disjoint V W := by
  obtain ⟨D,hd⟩ := rail_exists B (U ∪ W)
  have hu : U ⊆ arena (U ∪ W) D := Finset.subset_union_left.trans Finset.subset_union_left
  have hw : W ⊆ arena (U ∪ W) D := Finset.subset_union_right.trans Finset.subset_union_left
  have hn : ¬ V ⊆ arena (U ∪ W) D := fun hh => not_le.mpr hr
    ((rail_mono _ (Finset.union_subset hu hh)).trans (hd.small.trans hc))
  obtain ⟨F,hf,_⟩ := h.jump hr
  exact (hf.outer hd hu hn).mono_right hw

namespace Circle
variable (h : Circle B U V W T I Z)
include h

lemma chord : U ≠ T := by
  intro he
  have h2 : railRank B (U ∪ W) ≤ 3 := by
    rw [he]
    exact h.w2.rev.three
  have h3 : railRank B (U ∪ I) ≤ 3 := by rw [he];exact h.w3.three
  have hn := rail_both B (show U ∪ W ∪ I ⊆ (U ∪ W) ∪ (U ∪ I) from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
    Finset.subset_union_left Finset.subset_union_left
  rw [rail_pair h.ok h.t0] at hn
  have := h.triangle;omega

lemma stretch : 3 ≤ railRank B (U ∪ W) := by
  have hn := rail_plus h.ok (Finset.Subset.refl (U ∪ W ∪ I))
  rw [rail_pair h.ok h.t4] at hn
  have := h.triangle;omega

lemma stride (hu : railRank B (U ∪ W) ≤ 3) :
    4 ≤ railRank B (U ∪ I) ∧ 4 ≤ railRank B (W ∪ I) := by
  have h1 := rail_both B (show U ∪ W ∪ I ⊆ (U ∪ W) ∪ (U ∪ I) from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
    Finset.subset_union_left Finset.subset_union_left
  have h2 := rail_both B (show U ∪ W ∪ I ⊆ (U ∪ W) ∪ (W ∪ I) from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
    Finset.subset_union_right Finset.subset_union_left
  rw [rail_pair h.ok h.t0] at h1
  rw [rail_pair h.ok h.t2] at h2
  have := h.triangle;omega

lemma sideways (hu : railRank B (U ∪ V) ≤ 2) :
    2 < railRank B (V ∪ W) ∧ railRank B (U ∪ W) ≤ 3 := by
  have ht := rail_both B (show U ∪ W ⊆ (U ∪ V) ∪ (V ∪ W) from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
    Finset.subset_union_right Finset.subset_union_left
  rw [rail_pair h.ok h.t1] at ht
  have := h.w1.three;have := h.stretch
  omega

lemma sidewide (hu : railRank B (U ∪ V) ≤ 2) :
    2 < railRank B (Z ∪ U) ∧ railRank B (V ∪ Z) ≤ 3 := by
  have ht := rail_both B (show V ∪ Z ⊆ (U ∪ V) ∪ (Z ∪ U) from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
    Finset.subset_union_left Finset.subset_union_right
  rw [rail_pair h.ok h.t0] at ht
  have := h.w5.three
  have hx := h.step.step.step.step.step.stretch
  rw [Finset.union_comm Z] at hx
  omega

lemma strictLeft (hu : 4 ≤ railRank B (U ∪ W)) :
    2 < railRank B (U ∪ V) ∧ 2 < railRank B (V ∪ W) := by
  have ht := rail_both B (show U ∪ W ⊆ (U ∪ V) ∪ (V ∪ W) from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
    Finset.subset_union_right Finset.subset_union_left
  rw [rail_pair h.ok h.t1] at ht
  have := h.w1.three;have := h.w0.three
  omega

lemma opposite (hu : railRank B (U ∪ V) ≤ 2) : 4 ≤ railRank B (W ∪ Z) := by
  have hg : 5 ≤ railRank B (W ∪ Z ∪ T) := by
    obtain ⟨D,hd⟩ := rail_exists B (W ∪ Z ∪ T)
    let Y := arena (W ∪ Z ∪ T) D
    have hw : W ⊆ Y := (Finset.subset_union_left.trans Finset.subset_union_left).trans
      Finset.subset_union_left
    have hz : Z ⊆ Y := (Finset.subset_union_right.trans Finset.subset_union_left).trans
      Finset.subset_union_left
    have ht : T ⊆ Y := Finset.subset_union_right.trans Finset.subset_union_left
    have hc := h.w5.center h.w1.rev h.ok hd hz hw h.t5 h.t2 h.t0 h.t1
      (Ne.symm h.step.step.chord) hu
    exact h.total hd (Finset.subset_union_left.trans hc) (Finset.subset_union_right.trans hc)
      hw ht (h.step.step.step.expand hd ht hz) hz
  have hs := rail_walk h.ok h.t2 (show W ⊆ W ∪ Z from Finset.subset_union_left)
    (Finset.Subset.refl (W ∪ Z ∪ T))
  have := h.w2.three;omega

lemma contracted (hu : railRank B (U ∪ V) ≤ 2) : Fair B U V W T I Z := by
  obtain ⟨hv,hl⟩ := h.sideways hu
  obtain ⟨hz,hr⟩ := h.sidewide hu
  obtain ⟨hui,hwi⟩ := h.stride hl
  rw [Finset.union_comm V Z] at hr
  obtain ⟨hzt,hvt⟩ := h.step.step.step.step.step.stride hr
  have ht := h.step.strictLeft hvt
  have hi := h.step.step.strictLeft hwi
  have hj := h.step.step.step.strictLeft (show 4 ≤ railRank B (T ∪ Z) from by
    rwa [Finset.union_comm])
  refine ⟨h.opposite hu,?_,?_,hv,ht.2,hi.2,hj.2,hz⟩
  · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨rail_side h.ok h.w1 h.t0 (by rwa [Finset.union_comm]) hv,h.d1.symm⟩,
        h.d2⟩,rail_apart h.ok h.t2 h.t4 hwi⟩
  exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨h.d5,rail_side h.ok h.w5.rev h.t1 hu
      (by rwa [Finset.union_comm])⟩,rail_apart h.ok h.t5 h.t3 hzt⟩,h.d4.symm⟩

end Circle
end Liu757

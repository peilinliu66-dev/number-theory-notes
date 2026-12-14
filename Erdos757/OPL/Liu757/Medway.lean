module

public import OPL.Liu757.DeepSound

@[expose] public section

/-!
# Rank four between every two columns; a failure to jump requires a true transverse partition
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace GaugeRing
variable (h : GaugeRing B U V W T I Z)
include h

lemma price : Wave B U V ∨ railRank B (U ∪ T ∪ I ∪ V) ≤ 3 ∨ U ∪ V = T ∪ I := by
  have hu : 2 < railRank B (T ∪ I ∪ U) := by
    rw [show T ∪ I ∪ U = U ∪ T ∪ I by ac_rfl]
    exact h.triple
  have hv : 2 < railRank B (T ∪ I ∪ V) := by
    rw [show T ∪ I ∪ V = V ∪ I ∪ T by ac_rfl]
    exact h.step.back.triple
  rcases h.c0 with hh|hh|hh|hh|hh
  · exact .inl hh
  · exact .inr (.inl hh)
  · omega
  · omega
  exact .inr (.inr hh)

lemma bridge (h₁ : Wave B V W) (h₂ : Wave B W T)
    (h₄ : Wave B I Z) (h₅ : Wave B Z U) : 5 ≤ railRank B (U ∪ T ∪ I ∪ V) := by
  obtain ⟨D,hd⟩ := rail_exists B (U ∪ T ∪ I ∪ V)
  let Y := arena (U ∪ T ∪ I ∪ V) D
  have hu : U ⊆ Y := (show U ⊆ U ∪ T ∪ I ∪ V from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto)).trans Finset.subset_union_left
  have ht : T ⊆ Y := (show T ⊆ U ∪ T ∪ I ∪ V from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto)).trans Finset.subset_union_left
  have hi : I ⊆ Y := (show I ⊆ U ∪ T ∪ I ∪ V from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto)).trans Finset.subset_union_left
  have hv : V ⊆ Y := Finset.subset_union_right.trans Finset.subset_union_left
  have hw := h₁.middle h₂.rev h.ok hd hv ht h.t1 h.t3 h.t2 h.e1
  have hz := h₄.middle h₅.rev h.ok hd hi hu h.t4 h.t0 h.t5 h.e4
  exact (h.full hu hv hw ht hi hz).trans hd.small

lemma across (hs : railRank B (U ∪ T ∪ I ∪ V) ≤ 3) : Wave B V W ∧ Wave B I Z := by
  have hb := rail_both B (show U ∪ V ∪ W ∪ T ∪ I ∪ Z ⊆
    (U ∪ T ∪ I ∪ V) ∪ (V ∪ I ∪ Z ∪ W) from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
    (show V ∪ I ⊆ U ∪ T ∪ I ∪ V from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
    (show V ∪ I ⊆ V ∪ I ∪ Z ∪ W from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
  have hw := h.wide
  have ht := (rail_pair h.ok h.t1).ge.trans
    (rail_mono B (show V ⊆ V ∪ I from Finset.subset_union_left))
  have hn : V ∪ W ≠ I ∪ Z := by
    intro hh
    have := h.step.diagonal hh;omega
  have hq := h.step.price
  have hp := h.step.step.step.step.price
  rw [show I ∪ V ∪ W ∪ Z = V ∪ I ∪ Z ∪ W by ac_rfl] at hp
  exact ⟨hq.resolve_right (by rintro (hh|hh); omega;contradiction),
    hp.resolve_right (by rintro (hh|hh); omega;exact hn hh.symm)⟩

lemma gate : 4 ≤ railRank B (U ∪ T ∪ I ∪ V) := by
  by_contra! hn
  have ha : railRank B (U ∪ T ∪ I ∪ V) ≤ 3 := by omega
  obtain ⟨hv,hi⟩ := h.across ha
  obtain ⟨ht,hu⟩ := h.step.back.across (by
    rw [show V ∪ I ∪ T ∪ U = U ∪ T ∪ I ∪ V by ac_rfl]; exact ha)
  have := h.bridge hv hu.rev hi ht.rev
  omega

lemma bill : Wave B U V ∨ U ∪ V = T ∪ I :=
  h.price.imp_right (fun hh => hh.resolve_left (by have := h.gate;omega))

lemma divide (hh : U ∪ V = T ∪ I) : 4 ≤ railRank B (U ∪ V) := by
  have := h.gate
  rwa [show U ∪ T ∪ I ∪ V = (U ∪ V) ∪ (T ∪ I) by ac_rfl,← hh,
    Finset.union_eq_left.mpr (Finset.Subset.refl _)] at this

lemma cross2 (hh : U ∪ V = T ∪ I) : V ∪ W = I ∪ Z ∨ W ∪ T = Z ∪ U := by
  by_contra! hn
  have hv := h.step.bill.resolve_right hn.1
  have hw := h.step.step.bill.resolve_right hn.2
  have hi := h.step.step.step.step.bill.resolve_right (Ne.symm hn.1)
  have hz := h.step.step.step.step.step.bill.resolve_right (Ne.symm hn.2)
  have hg := h.bridge hv hw hi hz
  rw [show U ∪ T ∪ I ∪ V = (U ∪ V) ∪ (T ∪ I) by ac_rfl,← hh,
    Finset.union_eq_left.mpr (Finset.Subset.refl _)] at hg
  have := rail_pairwise B h.t0 h.t1
  omega

end GaugeRing
end Liu757

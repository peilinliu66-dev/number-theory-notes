module

public import OPL.Liu757.GaugeRing

@[expose] public section

/-!
# Three coincident pairs cannot occupy two columns
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


lemma pair_bound (h : T ⊆ U) (B : Family α) :
    railRank B U + T.card ≤ railRank B T + (U.card : ℤ) := by
  obtain ⟨D,hd⟩ := rail_exists B T
  have hprice := rail_le hd.sub U
  have hu : U ∪ verts D ⊆ (T ∪ verts D) ∪ (U \ T) := by
    intro i hi
    simp only [Finset.mem_union,Finset.mem_sdiff] at hi ⊢
    tauto
  have hu' := (Finset.card_le_card hu).trans (Finset.card_union_le ..)
  have := Finset.card_sdiff_add_card_eq_card h
  rw [hd.value]
  unfold rankBill at *
  omega

lemma eq_pair (hu : U.card = 2) (hv : V.card = 2) (hne : U ≠ V) :
    3 ≤ (U ∪ V).card := by
  have hh : U ⊂ U ∪ V := by
    refine ⟨Finset.subset_union_left,fun hs => ?_⟩
    exact hne (Finset.eq_of_subset_of_card_le
      (Finset.subset_union_right.trans hs) (hu.trans hv.symm).le).symm
  have := Finset.card_lt_card hh;omega

namespace GaugeRing
variable (h : GaugeRing B U V W T I Z)
include h

lemma diagonal (ha : U ∪ V = T ∪ I) :
    railRank B (U ∪ T ∪ I ∪ V) ≤ railRank B (U ∪ T) + 1 := by
  have he : U ∪ T ∪ I ∪ V = U ∪ V := by
    rw [show U ∪ T ∪ I ∪ V = (U ∪ V) ∪ (T ∪ I) by ac_rfl,← ha];simp
  have hp := pair_bound (show U ∪ T ⊆ U ∪ T ∪ I ∪ V from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto)) B
  rw [he,Finset.card_union_of_disjoint h.d0,h.t0,h.t1] at hp
  have := eq_pair h.t0 h.t3 h.k0
  rw [he];omega

set_option maxHeartbeats 800000 in
lemma triple : 2 < railRank B (U ∪ T ∪ I) := by
  by_contra! ha
  have hb : 5 ≤ railRank B (V ∪ I ∪ Z ∪ W) := by
    have hq := rail_both B
      (show U ∪ V ∪ W ∪ T ∪ I ∪ Z ⊆ (U ∪ T ∪ I) ∪ (V ∪ I ∪ Z ∪ W) from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
      (show I ⊆ U ∪ T ∪ I from Finset.subset_union_right)
      (show I ⊆ V ∪ I ∪ Z ∪ W from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
    rw [rail_pair h.ok h.t4] at hq
    have := h.wide;omega
  have vw := h.c1.broad h.ok h.t1 h.t2 hb
  have iz := h.c4.broad h.ok h.t4 h.t5 (by
    rw [show I ∪ V ∪ W ∪ Z = V ∪ I ∪ Z ∪ W by ac_rfl];exact hb)
  have hc : 4 ≤ railRank B (Z ∪ W ∪ T ∪ U) := by
    have hq := rail_both B
      (show U ∪ V ∪ W ∪ T ∪ I ∪ Z ⊆ (U ∪ T ∪ I) ∪ ((Z ∪ W ∪ T ∪ U) ∪ V) from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
      (show U ⊆ U ∪ T ∪ I from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
      (show U ⊆ Z ∪ W ∪ T ∪ U ∪ V from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
    rw [rail_pair h.ok h.t0] at hq
    have ht := rail_walk h.ok h.t2 (show W ⊆ Z ∪ W ∪ T ∪ U from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
      (Finset.Subset.refl (Z ∪ W ∪ T ∪ U ∪ V))
    have := vw.rev.three;have := h.wide;omega
  have hd : 2 < railRank B (W ∪ T) := by
    have hp := rail_both B
      (show U ∪ T ∪ I ∪ W ⊆ (U ∪ T ∪ I) ∪ (W ∪ T) from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
      (show T ⊆ U ∪ T ∪ I from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto)) Finset.subset_union_right
    rw [rail_pair h.ok h.t3] at hp
    have := h.face (e:=U ∪ T ∪ I ∪ W) (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto) (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto) (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto) (.inl (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
    omega
  have hz : Wave B Z U := by
    rcases h.c5 with hh|hh|hh|hh|hh
    · exact hh
    · omega
    · have := rail_mono B (show W ∪ T ⊆ W ∪ T ∪ Z from Finset.subset_union_left);omega
    · have := rail_mono B (show W ∪ T ⊆ W ∪ T ∪ U from Finset.subset_union_left);omega
    have hl := rail_mono B (show T ∪ U ⊆ U ∪ T ∪ I from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
    have hj := pair_bound (show T ∪ U ⊆ Z ∪ W ∪ T ∪ U from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto)) B
    have hn : Z ∪ W ∪ T ∪ U = Z ∪ U := by
      rw [show Z ∪ W ∪ T ∪ U = (Z ∪ U) ∪ (W ∪ T) by ac_rfl,← hh];simp
    have := eq_pair h.t3 h.t0 h.k3
    rw [hn,Finset.card_union_of_disjoint h.d5,h.t5,h.t0] at hj
    rw [hn] at hc;omega
  obtain ⟨D,hs⟩ := rail_exists B (U ∪ T ∪ I)
  have hu : U ⊆ arena (U ∪ T ∪ I) D :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have ht : I ⊆ arena (U ∪ T ∪ I) D := Finset.subset_union_right.trans Finset.subset_union_left
  have hx := iz.middle hz.rev h.ok hs ht hu h.t4 h.t0 h.t5 h.e4
  have hg := h.face (e:=arena (U ∪ T ∪ I) D) hu
    ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
    ht (.inr hx)
  have := hs.small
  omega

end GaugeRing
end Liu757

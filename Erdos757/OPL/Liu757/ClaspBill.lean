module

public import OPL.Liu757.Clasp

@[expose] public section

/-!
# The exact incident saving for a contracted overlap
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Clasp

variable (h : Clasp O E e f U)
include h


lemma pos_count (I : Finset α) :
    (pos (clasp E e f U) I).card + (e ∩ I).card + (f ∩ I).card =
      (pos E I).card + (U ∩ I).card := by
  have hh := pos_add_edges I (show Disjoint (E \ {e,f}) {e,f} from Finset.sdiff_disjoint)
  rw [Finset.sdiff_union_of_subset h.both,pos_left (E:={e,f}),Finset.sum_insert
    (by simpa using h.diff),Finset.sum_singleton] at hh
  rw [clasp,pos_add_edges _ h.apart,pos_left (E:={U}),Finset.sum_singleton]
  omega

lemma pay (hs : B ⊆ clasp E e f U) (I : Finset α) :
    (pos B I).card + (f ∩ I).card ≤ (pos E I).card := by
  have ht := Finset.card_le_card (pos_mono hs (Finset.Subset.refl I))
  have hh := h.pos_count I
  have hc := Finset.card_le_card (Finset.inter_subset_inter h.left (Finset.Subset.refl I))
  omega

lemma max (I : Finset α) :
    (pos E I).card ≤ (pos (clasp E e f U) I).card + 4 := by
  have hs : e ∩ I ⊆ (e \ U) ∪ (U ∩ I) := by
    intro u hu
    obtain ⟨he,hi⟩ := Finset.mem_inter.mp hu
    by_cases hx : u ∈ U
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,hi⟩)
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,hx⟩)
  have hb := (Finset.card_le_card hs).trans (Finset.card_union_le ..)
  have hk := Finset.card_sdiff_add_card_eq_card h.left
  rw [h.size,h.top] at hk
  have hh := h.pos_count I
  have hf := (Finset.card_le_card (show f ∩ I ⊆ f from Finset.inter_subset_left)).trans_eq h.triple
  omega

lemma price : (fee O f : ℤ) + 1 ≤ pot O (clasp E e f U) := by
  have hm := bill_diff O h.both
  have hb : bill O {e,f} = 3 + fee O f := by simp [bill,h.diff,fee_mark h.top h.red]
  have hu : bill O {U} = 4 := by simp [bill,fee_pair O h.size]
  rw [hb] at hm
  have hd := h.risk.cost
  have hn := Finset.card_le_card h.room
  have ht := h.tau
  have hc := bill_add O h.apart
  rw [hu] at hc
  unfold pot potOn at hd ⊢
  change bill O (clasp E e f U) = _ at hc
  omega

lemma lower (hp : Reduces (clasp E e f U) P) :
    2 * (fee O f : ℤ) - 2 + (clasp E e f U \ total P).card ≤
      norm E O (total P) (verts (total P)) := by
  have hm := h.max (verts (total P))
  have ht := h.price
  have hv := pos_diff hp.sub (verts (total P))
  have hw := (h.admiss.mono (show clasp E e f U \ total P ⊆ clasp E e f U from
    Finset.sdiff_subset)).pos_bound (verts (total P))
  have hh := pot_reduction O hp.sub hp.same
  have hb := bill_lower O (clasp E e f U \ total P)
  unfold norm
  omega

lemma good (hs : B ⊆ clasp E e f U) (hb : Piece B) : Good O B := by
  have := Finset.card_le_card hs
  have := Finset.card_le_card (verts_mono hs)
  have hh := h.smaller
  exact h.risk.ih _ _ (by unfold measure at *;omega)
    (h.admiss.mono hs) hb

end Clasp
end Liu757

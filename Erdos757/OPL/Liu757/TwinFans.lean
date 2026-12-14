module

public import OPL.Liu757.RackExclusion

@[expose] public section

/-!
# Cubic fans at all common terminals
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Marina
variable (h : Marina O E Q Z A B)
include h


lemma enclosed : B ⊆ E ∩ O := h.second.elim (fun h => h.sub) (fun h => h.sub)
lemma unionIn : A ∪ B ⊆ E :=
  Finset.union_subset h.first.inside (h.enclosed.trans Finset.inter_subset_left)
lemma onLeft : Z ∈ A := h.first.mark h.toGlow
lemma onRight : Z ∈ B := h.second.elim (fun g => g.mark h.toGlow) (fun g => h.distinguished g)
lemma rightDeg (hv : v ∈ Z) : 2 ≤ deg B v := by
  have hv' := subset_verts h.onRight hv
  exact h.second.elim (fun g => (g.degree hv').1) (fun g => g.degree h.lin hv')
lemma leftDeg (hv : v ∈ Z) : deg A v = 2 :=
  (h.first.rail h.toGlow h.pair (h.enclosed.trans Finset.inter_subset_left)
    (fun _ hx => h.rightDeg hx)).1 _ hv

lemma cubic (hv : v ∈ Z) : deg E v = 3 ∧ deg (A ∪ B) v = 3 ∧ deg B v = 2 := by
  have hh := deg_add_inter A B v
  rw [h.pair.1,deg_single,ite_eq_left hv] at hh
  have := h.leftDeg hv
  have := h.rightDeg hv
  have := deg_subset h.unionIn v
  have := h.small (subset_verts h.mark hv) (h.cover hv)
  omega

lemma saturation (hv : v ∈ Z) : fan E v = fan (A ∪ B) v := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨he,hi⟩ := mem_fan.mp he
    exact mem_fan.mpr ⟨h.unionIn he,hi⟩
  rw [fan,fan,inc_singleton,inc_singleton,(h.cubic hv).1,(h.cubic hv).2.1]

lemma side (he : e ∈ E) (hn : ¬Disjoint e Z) : e ∈ A ∪ B := by
  obtain ⟨v,hi,hv⟩ := Finset.not_disjoint_iff.mp hn
  have hf : e ∈ fan E v := mem_fan.mpr ⟨he,hi⟩
  rw [h.saturation hv] at hf
  exact (mem_fan.mp hf).1

lemma wickAt (hv : v ∈ Z) : Wick O E Q Z v :=
  h.toGlow.wick (h.cubic hv).1 (h.cover hv)
    (h.first.planted (mem_endsC.mpr ⟨subset_verts h.onLeft hv,h.leftDeg hv⟩))

end Marina
end Liu757


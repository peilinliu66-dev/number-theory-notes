module

public import OPL.Liu757.Jib

@[expose] public section

/-!
# The exact degree contribution of the six arms
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

namespace Bows
variable (h : d.Bows u x y v z)
include h


set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1200000 in
lemma countAt (hn : i ∉ verts d.core) :
    deg d.crowd i = (if i ∈ ({x,y} : Finset α) then 3 else 0) +
      (if i ∈ ({u,v,z} : Finset α) then 2 else 0) := by
  let S := six.filter (fun j => i ∈ SixLegs.row {u,x} {v,y} {z,x} {u,y} {v,x} {z,y} j)
  have hh : deg d.crowd i = S.card := by
    have hy : d.crowd.filter (fun e => i ∈ e) = S.image (d.peg {u,x} {v,y} {z,x} {u,y} {v,x} {z,y}) := by
      ext e;constructor
      · intro he
        obtain ⟨he,hh⟩ := Finset.mem_filter.mp he
        obtain ⟨j,hj,hv,hr⟩ := h.named he hh hn
        exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hv⟩,hr⟩
      intro he
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hj,hv⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨by rw [d.wireshore,h.wires];exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj),Finset.mem_insert_of_mem hv⟩
    unfold deg
    rw [hy,Finset.card_image_of_injOn (h.inject.mono (show ↑S ⊆ (↑six : Set (Fin 7)) from
      fun _ hi => (Finset.mem_filter.mp hi).1))]
  rw [hh]
  have hxy : x ≠ y := by intro he; have := h.sizes.1; simp [he] at this
  have huv : u ≠ v := by
    intro he; have hh := h.sizes.2.1; rw [he,Finset.insert_idem] at hh
    have h0 := Finset.card_insert_le v ({z} : Finset α);simp only [Finset.card_singleton] at h0;omega
  have huz : u ≠ z := by
    intro he; have hh := h.sizes.2.1; rw [he,Finset.insert_comm z v,Finset.insert_eq_of_mem (Finset.mem_singleton_self z)] at hh
    have h0 := Finset.card_insert_le v ({z} : Finset α);simp only [Finset.card_singleton] at h0;omega
  have hvz : v ≠ z := by
    intro he; have hh := h.sizes.2.1; rw [he,Finset.insert_eq_of_mem (Finset.mem_singleton_self z)] at hh
    have h0 := Finset.card_insert_le u ({z} : Finset α);simp only [Finset.card_singleton] at h0;omega
  have hux : u ≠ x := by intro h0; exact Finset.disjoint_left.mp h.sizes.2.2 (show x ∈ ({x,y} : Finset α) by simp) (by rw [← h0];simp)
  have huy : u ≠ y := by intro h0; exact Finset.disjoint_left.mp h.sizes.2.2 (show y ∈ ({x,y} : Finset α) by simp) (by rw [← h0];simp)
  have hvx : v ≠ x := by intro h0; exact Finset.disjoint_left.mp h.sizes.2.2 (show x ∈ ({x,y} : Finset α) by simp) (by rw [← h0];simp)
  have hvy : v ≠ y := by intro h0; exact Finset.disjoint_left.mp h.sizes.2.2 (show y ∈ ({x,y} : Finset α) by simp) (by rw [← h0];simp)
  have hzx : z ≠ x := by intro h0; exact Finset.disjoint_left.mp h.sizes.2.2 (show x ∈ ({x,y} : Finset α) by simp) (by rw [← h0];simp)
  have hzy : z ≠ y := by intro h0; exact Finset.disjoint_left.mp h.sizes.2.2 (show y ∈ ({x,y} : Finset α) by simp) (by rw [← h0];simp)
  by_cases hu : i = u
  · subst i
    have hr : S = {1,2} := by
      ext j
      simp only [S,Finset.mem_filter];fin_cases j <;> simp [six,SixLegs.row,huv,huz,hux,huy]
    rw [hr]
    simp only [Finset.mem_insert,Finset.mem_singleton,huv,huz,hux,huy, or_false, false_or, true_or,or_true,if_true,if_false]
    decide
  by_cases hv : i = v
  · subst i
    have hr : S = {3,4} := by
      ext j
      simp only [S,Finset.mem_filter];fin_cases j <;> simp [six,SixLegs.row,huv.symm,hvz,hvx,hvy]
    rw [hr]
    simp only [Finset.mem_insert,Finset.mem_singleton,huv.symm,hvz,hvx,hvy, or_false, false_or, true_or,or_true,if_true,if_false]
    decide
  by_cases hz : i = z
  · subst i
    have hr : S = {5,6} := by
      ext j
      simp only [S,Finset.mem_filter];fin_cases j <;> simp [six,SixLegs.row,huz.symm,hvz.symm,hzx,hzy]
    rw [hr]
    simp only [Finset.mem_insert,Finset.mem_singleton,huz.symm,hvz.symm,hzx,hzy, or_false, false_or, true_or,or_true,if_true,if_false]
    decide
  by_cases hx : i = x
  · subst i
    have hr : S = {1,3,5} := by
      ext j
      simp only [S,Finset.mem_filter];fin_cases j <;> simp [six,SixLegs.row,hux.symm,hvx.symm,hzx.symm,hxy]
    rw [hr]
    simp only [Finset.mem_insert,Finset.mem_singleton,hux.symm,hvx.symm,hzx.symm,hxy, or_false, false_or, true_or,or_true,if_true,if_false]
    decide
  by_cases hy : i = y
  · subst i
    have hr : S = {2,4,6} := by
      ext j
      simp only [S,Finset.mem_filter];fin_cases j <;> simp [six,SixLegs.row,huy.symm,hvy.symm,hzy.symm,hxy.symm]
    rw [hr]
    simp only [Finset.mem_insert,Finset.mem_singleton,huy.symm,hvy.symm,hzy.symm,hxy.symm, or_false, false_or, true_or,or_true,if_true,if_false]
    decide
  have hr : S = ∅ := by
    ext j;simp only [S,Finset.mem_filter];fin_cases j <;> simp [six,SixLegs.row,hx,hy,hu,hv,hz]
  simp [hr,hx,hy,hu,hv,hz]

end Bows
end Dock
end Liu757

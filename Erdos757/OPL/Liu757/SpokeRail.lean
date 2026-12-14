module

public import OPL.Liu757.ArmSignal

@[expose] public section

/-!
# Two disjoint rails over a common spoke force exactly seven names
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


variable {β : Type*} [DecidableEq β] {R₀ T₀ : Family β} {s₀ : Finset β} {φ : β → α}


set_option synthInstance.maxSize 4000
lemma q8_rail : ∀ e ∈ q8, ∀ i ∈ e, deg q8 i = 2 → ∀ j ∈ e, deg q8 j = 2 →
    ∀ f ∈ q8, i ∈ f → ∀ g ∈ q8, j ∈ g → ¬ Disjoint f g := by
  simp only [Finset.not_disjoint_iff];decide +kernel

attribute [local irreducible] q8

lemma Avatar.spoke (h : Avatar D) (he : e ∈ D)
    (hf : f ∈ D) (hx : x ∈ e) (hf' : x ∈ f) (hx' : deg D x = 2)
    (hg : g ∈ D) (hy : y ∈ e) (hg' : y ∈ g) (hy' : deg D y = 2)
    (hd : Disjoint f g) : (verts D).card = 7 := by
  have hs := h.size.2.2
  rcases h with ⟨φ,hφ,rfl⟩|⟨φ,hφ,rfl⟩
  · rw [print_card hφ] at hs
    exact hs.trans (by decide)
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨l,hl',rfl⟩ := Finset.mem_image.mp hy
  simp only [Finset.mem_image,hφ.eq_iff,exists_eq_right] at hf' hg'
  rw [print_deg hφ] at hx' hy'
  obtain ⟨u,hu,hv⟩ := Finset.not_disjoint_iff.mp
    (q8_rail A hA j hj hx' l hl' hy' B hB hf' C hC hg')
  exact (Finset.disjoint_left.mp hd (Finset.mem_image_of_mem _ hu)
    (Finset.mem_image_of_mem _ hv)).elim

end Liu757

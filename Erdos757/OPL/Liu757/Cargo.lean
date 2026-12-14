module

public import OPL.Liu757.Dock

@[expose] public section

/-!
# Replacing the core costs at most one cover point (§11)
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable (d : Dock α)
attribute [local irreducible] f7

lemma collapse_on (i : Fin 7) : d.collapse (d.ρ i) = d.ρ (Masts.hinge i) := by
  unfold collapse fuse Masts.hinge
  by_cases h : i = 4 <;> simp [h]

lemma ticket (hc : Clean M) (hf : d.fixed ⊆ M)
    (hmove : ∀ e ∈ d.land, ∃ f ∈ M, f ⊆ e.image d.collapse) :
    τ d.E ≤ τ M + 1 := by
  obtain ⟨T,ht⟩ := hc.opt
  obtain ⟨S,hS,hs⟩ := name_pre
    (show T ∩ verts d.core ⊆ Finset.univ.image d.ρ by rw [← d.names];exact Finset.inter_subset_right)
  have seen (q : Finset (Fin 7)) (hq : q.image d.ρ ∈ d.fixed) : ¬Disjoint S q := by
    obtain ⟨u,hu⟩ := ht.1 _ (hf hq)
    obtain ⟨hu₁,hu₂⟩ := Finset.mem_inter.mp hu
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu₁
    have hv : d.ρ a ∈ T ∩ verts d.core := Finset.mem_inter.mpr ⟨hu₂,d.loc a⟩
    simp only [hs,Finset.mem_image,d.same, exists_eq_right] at hv
    exact Finset.not_disjoint_iff.mpr ⟨a,hv,ha⟩
  obtain ⟨U,_,hcov,hnum,hreq⟩ := Masts.restore S (Finset.mem_powerset.mpr hS)
    (seen _ (by rw [← d.head];simp [fixed])) (seen _ (by rw [← d.tail]; simp [fixed]))
  have hmain : IsTransversal d.E ((T \ verts d.core) ∪ U.image d.ρ) := by
    intro e he
    by_cases hh : e ∈ d.core
    · obtain ⟨f,hf',rfl⟩ := Finset.mem_image.mp hh
      obtain ⟨i,hi⟩ := hcov _ hf'
      obtain ⟨hi₁,hi₂⟩ := Finset.mem_inter.mp hi
      exact ⟨d.ρ i,Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hi₁,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi₂)⟩⟩
    have hl : e ∈ d.land := Finset.mem_sdiff.mpr ⟨he,hh⟩
    obtain ⟨f,hf',hle⟩ := hmove _ hl
    obtain ⟨i,hi⟩ := ht.1 _ hf'
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_inter.mp hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (hle hi₁)
    refine ⟨x,Finset.mem_inter.mpr ⟨hx,?_⟩⟩
    by_cases hh : x ∈ verts d.core
    · rw [d.names] at hh
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
      rw [d.collapse_on] at hi₂
      have hv : d.ρ (Masts.hinge i) ∈ T ∩ verts d.core := Finset.mem_inter.mpr ⟨hi₂,d.loc _⟩
      simp only [hs,Finset.mem_image,d.same, exists_eq_right] at hv
      have hi0 : i ≠ 0 := by rintro rfl;exact d.no_hub hl hx
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hreq _ hi0 hv))
    have hne : x ≠ d.ρ 4 := by rintro rfl; exact hh (d.loc _)
    rw [collapse, fuse_other hne] at hi₂
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi₂,hh⟩)
  have hw := (tau_le hmain).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ d.inj] at hw
  have hei := Finset.card_sdiff_add_card_inter T (verts d.core)
  rw [hs,Finset.card_image_of_injective _ d.inj, ht.2] at hei
  omega
end Dock
end Liu757

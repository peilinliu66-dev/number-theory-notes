module

public import OPL.Liu757.Barge

@[expose] public section

/-!
# Every identification based at the common triple produces a minimal obstruction
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Dock
variable {d : Dock α}
attribute [local irreducible] f7

lemma direct_merge (hm : Smooth d) (ha : Arms d e f) (hd : Disjoint e f)
    (hj : ∀ {g}, g ∈ d.land → g ∈ d.O → ∀ {x}, x ∈ g → x ∈ verts d.core →
       ∀ {y}, y ∈ g → y ∈ verts d.core → x = y) : IsL3 d.seam := by
  have hc : ∀ I ∈ d.fixed, ∀ g ∈ d.land ∩ d.O, (d.close g ∩ I).card ≤ 1 := by
    intro I hi g hg
    obtain ⟨hg,ho⟩ := Finset.mem_inter.mp hg
    have hs := Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl (d.close g))
      (show I ⊆ verts d.core from (subset_verts hi).trans d.internal))
    have hh : (d.close g ∩ verts d.core).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx,hv⟩ := Finset.mem_inter.mp hx
      obtain ⟨hy,hu⟩ := Finset.mem_inter.mp hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hy
      have hk : ∀ u, d.collapse u ∈ verts d.core → u ∈ verts d.core := by
        intro u hu
        by_cases ht : u = d.t
        · subst u;exact d.loc 4
        rwa [collapse,fuse_other ht] at hu
      exact congrArg _ (hj hg ho hi (hk i hv) hj' (hk j hu))
    exact hs.trans hh
  constructor
  · intro g hg
    rcases Finset.mem_union.mp hg with hg|hg
    · rcases Finset.mem_insert.mp hg with rfl|hg
      · exact d.head3
      exact (Finset.mem_singleton.mp hg).symm ▸ d.tail3
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hg
    exact (hm.size (Finset.mem_inter.mp hk).1).trans (d.old_labels.l3.card3 k hk)
  intro k hk l hl hn
  rcases Finset.mem_union.mp hk with hk|hk <;> rcases Finset.mem_union.mp hl with hl|hl
  · simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at hk hl
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl
    · exact (hn rfl).elim
    · rw [Finset.disjoint_iff_inter_eq_empty.mp d.cross];simp
    · rw [Finset.disjoint_iff_inter_eq_empty.mp d.cross.symm];simp
    exact (hn rfl).elim
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    rw [Finset.inter_comm];exact hc _ hk _ hi
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    exact hc _ hl _ hi
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
  exact ha.image_cross hd hi hj hn


end Dock

namespace Quay
variable (d : Quay α) [Infinite α]
attribute [local irreducible] f7

end Quay
end Liu757

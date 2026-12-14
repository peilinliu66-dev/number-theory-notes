module

public import OPL.Liu757.Sleeve

@[expose] public section

/-!
# Pruning the two anchors and paying one contact out of two
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Braces

variable (h : Braces O E e x y z f g)
include h


lemma prune (ht : IsTransversal (stub E e x) T) :
    IsTransversal (del E e) (T \ e) := by
  intro I hI
  obtain ⟨l,hl⟩ := ht I (h.tail hI)
  obtain ⟨hi,hl⟩ := Finset.mem_inter.mp hl
  exact ⟨l,Finset.mem_inter.mpr ⟨hi,Finset.mem_sdiff.mpr
    ⟨hl,Finset.disjoint_left.mp (mem_del.mp hI).2 hi⟩⟩⟩

lemma carry (ht : IsTransversal (del E e) T) (hu : u ∈ T) (hf : u ∈ f) :
    IsTransversal E (insert z T) := by
  intro I hI
  by_cases hh : Disjoint I e
  · exact enlarge ht (Finset.subset_insert z _) I (mem_del.mpr ⟨hI,hh⟩)
  obtain ⟨w,hw,hwe⟩ := Finset.not_disjoint_iff.mp hh
  rcases h.choices hI hw hwe with rfl|rfl|rfl
  · exact ⟨z,Finset.mem_inter.mpr ⟨h.flip.root,by simp⟩⟩
  · exact ⟨u,Finset.mem_inter.mpr ⟨hf,Finset.mem_insert_of_mem hu⟩⟩
  exact ⟨z,Finset.mem_inter.mpr ⟨h.right.side.tip,by simp⟩⟩

lemma tau : τ (del E e) + 2 = τ E := by
  have he : e.erase x ∈ stub E e x := Finset.mem_insert_self _ _
  obtain ⟨T,ht,hy,hz⟩ := h.cut.exact.2.2.2 _ (subset_verts he h.left.root) _
    (subset_verts he h.right.root)
  have ht' := tau_le (h.prune ht.1)
  have hi : ({y,z}:Finset α) ⊆ T ∩ e :=
    Finset.insert_subset (Finset.mem_inter.mpr ⟨hy,h.root⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hz,h.flip.root⟩))
  have hc := Finset.card_le_card hi
  rw [Finset.card_pair h.yz] at hc
  have hd := Finset.card_sdiff_add_card_inter T e
  rw [ht.2,h.cut.cost] at hd
  refine le_antisymm (by omega) ?_
  obtain ⟨U,hu⟩ := h.clean.opt
  have hv := h.carry (enlarge hu.1 (Finset.subset_insert y _))
    (Finset.mem_insert_self ..) h.left.side.tip
  have := (tau_le hv).trans (Finset.card_insert_le ..)
  have := Finset.card_insert_le y U
  have := hu.2
  omega

lemma avoided (hu : u ∈ f) : ¬ Available (del E e) u := by
  rintro ⟨T,hT,hut⟩
  have hb := (tau_le (h.carry hT.1 hut hu)).trans (Finset.card_insert_le ..)
  rw [hT.2] at hb
  have := h.tau
  omega

lemma unpaid (hu : u ∈ sleeve f g y z) : ¬ Available (del E e) u :=
  (h.hit hu).elim (fun hh => h.avoided hh) (fun hh => h.flip.avoided hh)

lemma two (hu : u ∈ sleeve f g y z) (hv : v ∈ sleeve f g y z) :
    ∃ T, IsTransversal (del E e) T ∧ u ∈ T ∧ v ∈ T ∧ T.card ≤ τ (del E e) + 1 := by
  have hu' := Finset.disjoint_right.mp h.away hu
  have hv' := Finset.disjoint_right.mp h.away hv
  obtain ⟨T,hT,huT,hvT⟩ := h.cut.exact.2.2.2 _ (h.lift (h.region hu) hu') _
    (h.lift (h.region hv) hv')
  refine ⟨_,h.prune hT.1,Finset.mem_sdiff.mpr ⟨huT,hu'⟩,Finset.mem_sdiff.mpr ⟨hvT,hv'⟩,?_⟩
  obtain ⟨i,hi⟩ := hT.1 _ (Finset.mem_insert_self _ _ : e.erase x ∈ stub E e x)
  have hne : 0 < (T ∩ e).card := Finset.card_pos.mpr ⟨i,Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp hi).2,(Finset.mem_erase.mp (Finset.mem_inter.mp hi).1).2⟩⟩
  have hd := Finset.card_sdiff_add_card_inter T e
  rw [hT.2,h.cut.cost] at hd
  have := h.tau
  omega

end Braces
end Liu757

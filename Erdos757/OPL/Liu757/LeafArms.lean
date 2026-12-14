module

public import OPL.Liu757.LeafFar

@[expose] public section

/-!
# A single retained arm would suffice for a contradiction
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a b : Frame α} {u v i l : α}


namespace Far

variable (h : Far O E a b e f x y z)
include h


lemma meets_second (hg : g ∈ brush E a e f x y z) (hi : ¬Disjoint g a.int)
    (hn : g ≠ {z,x,y}) : g ∈ b.rows := by
  rw [←h.cut]
  refine mem_inc.mpr ⟨hg,?_⟩
  intro hd
  have hg' := mem_del.mpr ⟨hg,hd⟩
  obtain ⟨T,hT,ht,_⟩ := h.remainder.crit.saving h.remainder.clean hg'
  have hh : {z,x,y} ∈ (del (brush E a e f x y z) b.int).erase g :=
    Finset.mem_erase.mpr ⟨hn.symm,h.kept⟩
  obtain ⟨w,hw⟩ := hT.1 _ hh
  obtain ⟨hw,hw'⟩ := Finset.mem_inter.mp hw
  have hiT := Finset.card_pos.mpr (show (T ∩ a.int).Nonempty from
    ⟨w,Finset.mem_inter.mpr ⟨hw',h.shelf hw⟩⟩)
  have hh' := Finset.card_sdiff_add_card_inter T a.int
  have hhit : IsTransversal (del (del E a.int) b.int) (T \ a.int) := by
    rw [del_del,Finset.union_comm,←del_del]
    apply shrink
    apply hT.1.mono
    intro j hj
    obtain ⟨hj,hji⟩ := mem_del.mp hj
    obtain ⟨hj,hjb⟩ := mem_del.mp hj
    exact Finset.mem_erase.mpr ⟨fun he => hi (he ▸ hji),
      mem_del.mpr ⟨h.small (mem_del.mpr ⟨hj,hji⟩),hjb⟩⟩
  obtain ⟨u,hu,hban⟩ := h.blocked
  obtain ⟨U,_,hU,hUu,hcov⟩ := b.one (h.reaches hu)
  have hj : Inc (del E a.int) b.int ⊆ b.rows := by
    rw [←h.cut]
    intro j hj
    exact mem_inc.mpr ⟨h.small (mem_inc.mp hj).1,(mem_inc.mp hj).2⟩
  have := h.tau
  exact hban ⟨_,optimal (restore hhit (hcov.mono hj))
    ((Finset.card_union_le ..).trans (by omega)),Finset.mem_union_right _ hUu⟩

lemma arms : e ∈ b.rows ∧ f ∈ b.rows :=
  ⟨h.meets_second h.arm₁ (Finset.not_disjoint_iff.mpr ⟨x,h.xe,h.xi⟩) h.beam.symm,
   h.meets_second h.arm₂ (Finset.not_disjoint_iff.mpr ⟨y,h.flip.xe,h.flip.xi⟩) h.beam'.symm⟩

lemma alone : del (brush E a e f x y z) b.int = {{z,x,y}} := by
  have hs := Finset.singleton_subset_iff.mpr h.kept
  apply (Finset.Subset.antisymm _ hs)
  by_contra hn
  obtain ⟨g,hg,hne,ht⟩ := links_live h.remainder.joined ⟨hs,hn⟩ (Finset.singleton_nonempty _)
  have hv : ¬Disjoint g a.int := fun hd => ht (hd.mono_right (by simpa [verts] using h.shelf))
  exact b.touch (h.meets_second (mem_del.mp hg).1 hv (fun hh =>
    hne (Finset.mem_singleton.mpr hh))) (mem_del.mp hg).2

lemma contained : del E a.int ⊆ b.rows := by
  intro g hg
  have hh := h.small hg
  by_cases hv : Disjoint g b.int
  · have he := mem_del.mpr ⟨hh,hv⟩
    rw [h.alone,Finset.mem_singleton] at he
    exact False.elim (h.outside (he ▸ hg))
  rw [←h.cut]
  exact mem_inc.mpr ⟨hh,hv⟩

lemma reverse : b.ext ⊆ a.int := by
  have hx := (Finset.mem_union.mp (Frame.labels h.arms.1 h.xe)).resolve_left
    (Finset.disjoint_right.mp h.apart h.xi)
  have hy := (Finset.mem_union.mp (Frame.labels h.arms.2 h.flip.xe)).resolve_left
    (Finset.disjoint_right.mp h.apart h.flip.xi)
  rw [Frame.ext_eq hx hy h.xne]
  exact Finset.insert_subset h.xi (Finset.singleton_subset_iff.mpr h.flip.xi)

lemma joined : E = a.rows ∪ b.rows := by
  apply Finset.Subset.antisymm _ (Finset.union_subset h.ha.sub h.lifted.sub)
  intro g hg
  by_cases ht : Disjoint g a.int
  · exact Finset.mem_union_right _ (h.contained (mem_del.mpr ⟨hg,ht⟩))
  rcases h.entry (mem_inc.mpr ⟨hg,ht⟩) with hh|rfl|rfl
  · exact Finset.mem_union_left _ hh
  · exact Finset.mem_union_right _ h.arms.1
  exact Finset.mem_union_right _ h.arms.2

lemma six : τ E = 6 := by
  have hh := h.tau
  rw [h.alone] at hh
  have hs : τ ({{z,x,y}} : Family α) = 1 := by
    have hpos := h.remainder.crit.save h.remainder.clean h.kept
    rw [h.alone,Finset.erase_singleton,tau_empty] at hpos
    exact hpos.symm
  rw [h.toCrossing.tau]
  omega

end Far

end Liu757

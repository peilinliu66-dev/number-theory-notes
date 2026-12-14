module

public import OPL.Liu757.Rewired

@[expose] public section

/-!
# Two incompatible requests attached at a common new point
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}

structure Flare (G : Family α) (v : α) (e f : Finset α) : Prop where
  clean : Clean G
  fresh : v ∉ verts G
  left : v ∈ e
  right : v ∈ f
  each : ∀ x ∈ e.erase v ∪ f.erase v, Available G x
  first : (e.erase v).Nonempty
  last : (f.erase v).Nonempty
  incompatible : ¬ Can G {e.erase v,f.erase v}

namespace Flare

variable (h : Flare G v e f)
include h


lemma separate : Disjoint (e.erase v) (f.erase v) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨T,hT,ht⟩ := h.each x (Finset.mem_union_left _ hx)
  apply h.incompatible
  refine ⟨T,hT,?_⟩
  intro g hg
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl|rfl
  · exact ⟨_,Finset.mem_inter.mpr ⟨hx,ht⟩⟩
  exact ⟨_,Finset.mem_inter.mpr ⟨hy,ht⟩⟩

lemma ne : e ≠ f := by
  intro heq
  obtain ⟨x,hx⟩ := h.first
  exact Finset.disjoint_left.mp h.separate hx (heq ▸ hx)

lemma apart : Disjoint G {e,f} := by
  apply Finset.disjoint_left.mpr
  intro g hg hg'
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg'
  rcases hg' with rfl|rfl
  · exact h.fresh (subset_verts hg h.left)
  exact h.fresh (subset_verts hg h.right)

lemma covered : Clean (G ∪ {e,f}) := by
  intro g hg
  rcases Finset.mem_union.mp hg with hg|hg
  · exact h.clean _ hg
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl|rfl
  · exact ⟨v,h.left⟩
  exact ⟨v,h.right⟩

lemma ext : verts (G ∪ {e,f}) ⊆ insert v (verts G) := by
  intro x hx₀
  by_cases hv : x = v
  · simp [hv]
  apply Finset.mem_insert_of_mem
  obtain ⟨g,hg,hx⟩ := mem_verts.mp hx₀
  rcases Finset.mem_union.mp hg with hg|hg
  · exact subset_verts hg hx
  have h' : x ∈ e.erase v ∪ f.erase v := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hv,hx⟩)
    exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hv,hx⟩)
  obtain ⟨T,hT,ht⟩ := h.each x h'
  exact hT.sub ht

lemma plus : τ G + 1 ≤ τ (G ∪ {e,f}) := by
  by_contra! hn
  obtain ⟨T,hT⟩ := h.covered.opt
  have hm := optimal (hT.1.mono (show G ⊆ G ∪ {e,f} from Finset.subset_union_left))
    (by rw [hT.2];omega)
  have hp (g : Finset α) (hg : g ∈ ({e,f} : Family α)) : (g.erase v ∩ T).Nonempty := by
    obtain ⟨x,hx⟩ := hT.1 _ (Finset.mem_union_right _ hg)
    obtain ⟨hx,ht⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr
      ⟨fun heq => h.fresh (heq ▸ hm.sub ht),hx⟩,ht⟩⟩
  apply h.incompatible
  refine ⟨T,hm,?_⟩
  intro g hg
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl|rfl
  · exact hp e (by simp)
  exact hp f (by simp)

lemma need (hr : Reduces (G ∪ {e,f}) P) : ({e,f} : Family α) ⊆ total P := by
  intro g hg
  have hw : ∃ k ∈ ({e,f} : Family α), (k.erase v).Nonempty ∧
      ∀ l ∈ ({e,f} : Family α), l ≠ g → l = k := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at *
    rcases hg with rfl|rfl
    · exact ⟨f,.inr rfl,h.last,by grind⟩
    exact ⟨e,.inl rfl,h.first,by grind⟩
  obtain ⟨k,hk,⟨x,hx⟩,hkl⟩ := hw
  have hw : x ∈ e.erase v ∪ f.erase v := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact Finset.mem_union_left _ hx
    exact Finset.mem_union_right _ hx
  obtain ⟨T,hT,ht⟩ := h.each _ hw
  apply hr.need h.covered
  have hu : IsTransversal ((G ∪ {e,f}).erase g) T := by
    intro l hl
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hl
    rcases Finset.mem_union.mp h₂ with h₂|h₂
    · exact hT.1 _ h₂
    rw [hkl l h₂ h₁]
    exact ⟨x,Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx).2,ht⟩⟩
  have := h.plus
  have := tau_le hu
  have := hT.2
  omega

end Flare
end Liu757

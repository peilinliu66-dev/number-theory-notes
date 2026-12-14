module

public import OPL.Liu757.Joinery

@[expose] public section

/-!
# Two sides of the compressed pair
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

structure Border (d : Dock α) (e f : Finset α) (w : α) (W : Finset α) : Prop where
  top : d.top ⊆ W
  foot : Disjoint d.foot W
  touch : w ∈ W
  sort : ∀ g ∈ d.keep e f, g ⊆ W ∨ Disjoint g W

namespace Over
variable {w : α} (h : Over d e f w)
include h

lemma third : ∃ g ∈ d.keep e f, w ∈ g := by
  have hh := h.calm.away (mem_fan.mpr ⟨(Finset.mem_sdiff.mp h.first.edge).1,h.first.tip⟩)
    h.first_touch (h.not_rim 1)
  rw [← d.dry h.outside] at hh
  by_contra! hn
  have hb : d.land.filter (w ∈ ·) ⊆ ({e,f} : Family α) := by
    intro g hg
    obtain ⟨hg,hw⟩ := Finset.mem_filter.mp hg
    by_contra h'
    exact hn g (Finset.mem_sdiff.mpr ⟨hg,h'⟩) hw
  have hd := hh.trans (Finset.card_le_card hb)
  rw [Finset.card_pair h.diff] at hd;omega

lemma split :
    ∃ D F, d.shortdeck e f w = D ∪ F ∧ d.top ∈ D ∧ d.foot ∈ F ∧ Disjoint (verts D) (verts F) := by
  obtain ⟨P,hp⟩ := h.admiss.clean.reduce
  obtain ⟨g,hg,hw⟩ := h.third
  have hh : (d.mooring e f w).old = d.cabin e f w := h.transit.left
  apply h.sound.split hp rfl
  exact h.sound.pair_head hp rfl
    (show d.tie w ∈ (d.mooring e f w).old by rw [hh];exact Finset.mem_insert_self ..)
    h.tie_size (Finset.mem_insert_self ..) (fun _ hi hv => (h.one_of hi hv).symm)
    (show g ∈ (d.mooring e f w).old by rw [hh];exact Finset.mem_insert_of_mem hg)
    (fun ho => h.distinct (ho.symm ▸ hg))
    (Finset.not_disjoint_iff.mpr ⟨w,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),hw⟩)

lemma border : ∃ W, Border d e f w W := by
  obtain ⟨D,F,ht,he,hf,hd⟩ := h.split
  have hh : ∀ g ∈ d.shortdeck e f w, g ⊆ verts D ∨ Disjoint g (verts D) := by
    intro g hg
    rw [ht] at hg
    rcases Finset.mem_union.mp hg with hg|hg
    · exact .inl (subset_verts hg)
    exact .inr (hd.symm.mono_left (subset_verts hg))
  refine ⟨verts D,subset_verts he,hd.symm.mono_left (subset_verts hf),?_,
    fun g hg => hh _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem hg))⟩
  have hs := (hh _ h.present).resolve_right (fun hd => Finset.disjoint_left.mp hd
    (Finset.mem_insert_self ..) (subset_verts he (Finset.mem_insert_self ..)))
  exact hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

end Over
end Dock
end Liu757

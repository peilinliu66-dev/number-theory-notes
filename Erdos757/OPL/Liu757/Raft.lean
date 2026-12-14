module

public import OPL.Liu757.TowLine

@[expose] public section

/-!
# Every surviving piece reaches a rim of the merged system
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


attribute [local irreducible] f7
namespace Dock
variable {d : Dock α}
lemma Berthed.reaches (h : Berthed d P) (hd : D ∈ P) :
    ∃ x ∈ verts D, x ∈ d.top ∪ d.foot := by
  obtain ⟨e,he⟩ := (h.red.piece _ hd).ne
  obtain ⟨x,hx⟩ := (h.red.piece _ hd).clean _ he
  by_contra! hn
  have hm : ∀ u ∈ verts d.core, d.collapse u ∉ verts D := by
    intro u hu hx
    rw [d.names] at hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    rw [d.collapse_on] at hx
    exact hn _ hx (by fin_cases i <;> simp [top,foot,Masts.hinge])
  rcases Finset.mem_union.mp (h.red.sub (sub_total hd he)) with hr|hr
  · exact hn _ (subset_verts he hx) (by
      rcases Finset.mem_insert.mp hr with rfl|hh
      · exact Finset.mem_union_left _ hx
      exact Finset.mem_union_right _ (Finset.mem_singleton.mp hh ▸ hx))
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨i,hi,hix⟩ := Finset.mem_image.mp hx
  have hg' := subset_verts (Finset.mem_sdiff.mp hg).1 hi
  apply hm _ (d.loc 1)
  apply d.src.piece.joined.spread (fun v => d.collapse v ∈ verts D) hg'
    (verts_mono d.inside (d.loc 1)) _ (hix.symm ▸ subset_verts he hx)
  intro z hz u hu hv v hw
  have hl : z ∈ d.land := Finset.mem_sdiff.mpr ⟨hz,fun hc => hm _ (subset_verts hc hu) hv⟩
  exact h.contained hd hl (Finset.mem_image_of_mem _ hu) hv (Finset.mem_image_of_mem _ hw)

lemma Berthed.propagate (h : Berthed d P) (hd : D ∈ P) (hg : g ∈ d.land)
    (hx : x ∈ g) (hv : d.collapse x ∈ verts D) {y : α} (hy : y ∈ g) :
    d.collapse y ∈ verts D :=
  h.contained hd hg (Finset.mem_image_of_mem _ hx) hv (Finset.mem_image_of_mem _ hy)

lemma Berthed.transfer (h : Berthed d P) (hd : D ∈ P) (hg : g ∈ d.sand)
    (hx : x ∈ g) (hv : x ∈ verts D) : g ⊆ verts D := by
  have he := d.sand_eq hg
  have := h.contained hd (d.sand_in hg) (show x ∈ d.close g by rw [he];exact hx) hv
  rwa [he] at this
end Dock

namespace Quay
variable (d : Quay α) [Infinite α]
lemma atHull (h : d.dock.Berthed P) (hd : D ∈ P) (hf : d.dock.foot ∈ D) :
    d.dock.ρ 1 ∈ verts D ∧ d.dock.ρ 3 ∈ verts D := by
  have hv {j : Fin 7} (hj : d.ρ j ∈ d.Z) : d.dock.ρ j ∈ verts D := by
    let p : α → Prop := fun y => d.dock.collapse y ∈ verts D
    have ht : p (d.ρ j) := by
      apply d.railTransfer p d.threeYes hj
      · intro g hg x hx h0 y hy
        exact h.propagate hd (d.dock.sand_in (Finset.mem_inter.mp (d.greenCargo hg)).1) hx h0 hy
      · intro g hg hx y hy
        apply h.propagate hd hg hx _ hy
        change d.dock.collapse (d.dock.ρ 5) ∈ verts D
        rw [d.dock.collapse_on]
        exact subset_verts hf (by simp [Dock.foot,Masts.hinge])
      intro g hg hx y hy h0
      exact h.propagate hd hg hy h0 hx
    have h4 : j ≠ 4 := by rintro rfl;simp [d.mark,d.name] at hj
    change d.dock.collapse (d.dock.ρ j) ∈ verts D at ht
    rw [d.dock.collapse_on,Masts.hinge,if_neg h4] at ht;exact ht
  exact ⟨hv d.oneYes,hv d.twoYes⟩

end Quay
end Liu757

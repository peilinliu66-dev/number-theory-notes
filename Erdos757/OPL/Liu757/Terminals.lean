module

public import OPL.Liu757.Beacon

@[expose] public section

/-!
# Exterior pairs of single arms and their supports
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

structure Leg (d : Dock α) (k : Fin 7) (U : Finset α) : Prop where
  two : U.card = 2
  off : Disjoint U (verts d.core)
  arm : Pendant d.land (insert (d.ρ k) U) (d.ρ k)

lemma leg_of {k : Fin 7} (hk : k ≠ 0) (h : d.BareAt k) (hw : d.secure) :
    ∃ U, d.Leg k U := by
  obtain ⟨g,hg⟩ := d.root hk
  have ho := (high_shore hw hg.edge hg.tip (d.loc _)).1
  have hh := d.src.lin.card3 _ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hg.edge).1,ho⟩)
  refine ⟨g.erase (d.ρ k),?_,?_,?_⟩
  · have := Finset.card_erase_add_one hg.tip;omega
  · apply Finset.disjoint_left.mpr
    intro i hi hv
    rw [d.names] at hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hn,hi⟩ := Finset.mem_erase.mp hi
    exact hn (congrArg d.ρ (h g hg.edge hg.tip j hi))
  rw [Finset.insert_erase hg.tip];exact hg

namespace Leg
variable {k m : Fin 7} (h : d.Leg k U)
include h

lemma avoids (a : Fin 7) : d.ρ a ∉ U :=
  fun hi => Finset.disjoint_left.mp h.off hi (d.loc _)

lemma bare : d.BareAt k := by
  intro g hg hi j hj
  rw [h.arm.only hg hi] at hj
  exact d.inj ((Finset.mem_insert.mp hj).resolve_right (h.avoids _))

lemma shift {p : Compass} (hm : p.π m = k) : (d.rekey p).Leg m U := by
  refine ⟨h.two,?_,?_⟩
  · rw [rekey_core];exact h.off
  rw [rekey_land]
  change Pendant d.land (insert (d.ρ (p.π m)) U) (d.ρ (p.π m))
  rw [hm];exact h.arm

lemma hue (hw : d.secure) : insert (d.ρ k) U ∈ d.O :=
  (high_shore hw h.arm.edge h.arm.tip (d.loc k)).1

lemma incident (hw : d.secure) : insert (d.ρ k) U ∈ d.E ∩ d.O :=
  Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h.arm.edge).1,h.hue hw⟩

lemma dif (h' : d.Leg m V) (hn : k ≠ m) : insert (d.ρ k) U ≠ insert (d.ρ m) V := by
  intro hh
  exact h.bare.avoid (Ne.symm hn) h.arm.edge h.arm.tip (hh.symm ▸ h'.arm.tip)

lemma split (h' : d.Leg m V) (hn : k ≠ m) (hw : d.secure) : U ≠ V := by
  have hl := d.src.lin.linear _ (h.incident hw) _ (h'.incident hw) (h.dif h' hn)
  intro hh
  have hb := Finset.card_le_card (show U ⊆ insert (d.ρ k) U ∩ insert (d.ρ m) V from
    Finset.subset_inter (Finset.subset_insert ..) (hh.symm ▸ Finset.subset_insert _ _))
  have := h.two;omega

lemma map : d.close (insert (d.ρ k) U) = insert (d.ρ (Masts.hinge k)) U := by
  rw [close,Finset.image_insert,d.collapse_on,collapse,fuse_same (h.avoids 4)]

lemma active (hw : d.secure) : insert (d.ρ (Masts.hinge k)) U ∈ d.seam := by
  rw [← h.map]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
    (Finset.mem_inter.mpr ⟨h.arm.edge,h.hue hw⟩))

end Leg

abbrev board (d : Dock α) := d.sand ∩ d.O

lemma board_fair (d : Dock α) : InQ d.board := d.sea.ordinary

end Dock
end Liu757

module

public import OPL.Liu757.RefitScore

@[expose] public section

/-!
# The only possible placement of the new triple
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace Fleet
variable (p : Fleet α)
open Dock
attribute [local irreducible] f7


variable {C : Family α} {n : Fin 7}


namespace Refit
variable {p : Fleet α} (h : p.Refit f)
local notation "B₁" => insert f p.d.sand
local notation "C₁" => insert f p.d.board
local notation "M₁" => p.across B₁
include h


local notation "Q₁" => p.dye p.left C₁

lemma highTip (hi : i ∈ f) : 3 ≤ deg M₁ i := by
  have hg : i ∉ verts p.d.core := Finset.disjoint_left.mp p.dry (h.sub hi)
  have hh := (p.outside (Finset.mem_union_left _ (h.sub hi))).2
  rw [← p.d.dry hg] at hh
  have hp := hh.trans (p.smooth.preserve (fun h => hg (h.symm ▸ p.d.loc 4)))
  have ha := hp.trans (deg_subset p.deposit i)
  have hb := deg_add_inter p.cargo {p.heel,p.toe} i
  have hc := deg_add_inter ({p.heel}:Family α) {p.toe} i
  have hd := deg_subset (show p.cargo ⊆ p.mid from Finset.subset_insert ..) i
  rw [Finset.singleton_union,deg_single,deg_single] at hc
  have he : ¬ (i ∈ p.heel ∧ i ∈ p.toe) := fun h' => Finset.disjoint_left.mp p.free
    ((Finset.mem_insert.mp h'.1).resolve_left (fun h => hg (h.symm ▸ p.d.loc 5)))
    ((Finset.mem_insert.mp h'.2).resolve_left (fun h => hg (h.symm ▸ p.d.loc 6)))
  rw [h.all,←Finset.singleton_union,deg_union (by simp [p.emptyRoad h.sub]),deg_single,ite_eq_left hi]
  split_ifs at hc
  · exact False.elim (he ⟨by assumption, by assumption⟩)
  all_goals omega

open Block

omit h in
set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
lemma profile :
    ∀ t : Fin 3, ∀ g ∈ Block.base t, (∀ j ∈ g, j ∈ interior → 3 ≤ deg (Block.base t) j) →
      t = 0 ∧ g = {1,3,4} := by decide +kernel

lemma place (ha : a.On Q₁ M₁) (hf : f ∈ a.rows) (hc : credit M₁ a.int = 2) :
    a.t = 0 ∧ f = ({1,3,4}: Finset (Fin 9)).image a.g := by
  obtain ⟨g,hg,he⟩ := Finset.mem_image.mp hf
  have ht {j : Fin 9} (hj : j ∈ g) (hi : j ∈ interior) : 3 ≤ deg (Block.base a.t) j := by
    have h0 : a.g j ∈ a.int := Finset.mem_image_of_mem _ hi
    have h1 := h.highTip (show a.g j ∈ f from he ▸ Finset.mem_image_of_mem _ hj)
    rw [←print_deg a.inj]
    change 3 ≤ deg a.rows (a.g j)
    rw [←ha.intact hc]
    exact h1.trans (by
      rw [←inc_singleton,←inc_singleton]
      apply Finset.card_le_card
      intro t ht
      obtain ⟨ht,hs⟩ := mem_inc.mp ht
      exact mem_inc.mpr ⟨mem_inc.mpr ⟨ht,fun h => hs (h.mono_right (Finset.singleton_subset_iff.mpr h0))⟩,hs⟩)
  obtain ⟨ha,hb⟩ := profile _ _ hg (fun _ hj hi => ht hj hi)
  exact ⟨ha,by rw [←he,hb]⟩
end Refit

end Fleet
end Liu757


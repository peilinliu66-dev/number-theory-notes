module

public import OPL.Liu757.RefitPocket

@[expose] public section

/-!
# The exterior jumper contradicts intactness; there is no secured F core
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


theorem impossible : False := by
  obtain ⟨a,ha,hf,hc⟩ := h.intact
  have ht : a.g 3 ∈ f := by
    rw [(h.place ha hf hc).2]
    exact Finset.mem_image_of_mem _ (by decide)
  have hi : a.g 3 ∈ a.int := Finset.mem_image_of_mem a.g (show (3:Fin 9) ∈ Block.interior by decide)
  rcases Finset.mem_union.mp (h.sub ht) with hw|hz
  · obtain ⟨F,hr⟩ := p.ring.w2.runway p.pick.j2
    exact hr.forward.escape (Finset.not_disjoint_iff.mpr ⟨_,hw,hi⟩)
      ((h.noTouch ha hf hc (show p.port ∈ p.block by simp [block,jaws])).mono_left
        (Finset.subset_insert ..)) (a.g 2) (h.narrow ha hf hc)
  obtain ⟨F,hr⟩ := p.ring.w5.runway p.pick.j5
  exact hr.forward.escape (Finset.not_disjoint_iff.mpr ⟨_,hz,hi⟩)
    ((h.noTouch ha hf hc (show p.left ∈ p.block by simp [block,jaws])).mono_left
      (Finset.subset_insert ..)) (a.g 2) (h.narrow ha hf hc)

end Refit
end Fleet

theorem Dock.notSecure (d : Dock α) : ¬ d.secure := by
  intro h
  obtain ⟨p⟩ := Dock.fleet h
  obtain ⟨f,hf,hq⟩ := p.newTriple
  exact (show p.Refit f from ⟨hf,hq⟩).impossible

end Liu757


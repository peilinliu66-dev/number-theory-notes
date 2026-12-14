module

public import OPL.Liu757.RealRunway

@[expose] public section

/-!
# A witness on each side survives the actual shortening
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


lemma Jumper.into (h : Jumper B U V F) (hs : SpanWitness B I D) (hu : U ⊆ arena I D)
    (he : e ∈ F) (hx : i ∈ e) (hi : i ∈ arena I D) (hn : i ∉ U) : V ⊆ arena I D := by
  by_contra hh
  apply hn
  rw [←(h.locked hs hu hh).2]
  exact Finset.mem_inter.mpr ⟨subset_verts he hx,hi⟩

namespace Fleet
variable (p : Fleet α)
open Dock
attribute [local irreducible] f7


variable {C : Family α} {n : Fin 7}


namespace Nip
variable {p : Fleet α} {w : α} (h : p.Nip x y w)
local notation "B₁" => p.inset x y w
local notation "M₁" => p.across B₁
include h


lemma Wavoid (h1 : Runway p.d.board p.W p.V D) (h2 : Runway p.d.board p.W p.T F) :
    {x,y,w} ∉ D ∨ {x,y,w} ∉ F := by
  by_contra! hh
  obtain ⟨N,hn⟩ := rail_exists p.d.board p.tips
  have hW : p.W ⊆ arena p.tips N := Finset.subset_union_left.trans Finset.subset_union_left
  have hy : y ∈ arena p.tips N := Finset.mem_union_left _ h.yt
  have hy' : y ∉ p.W := Finset.disjoint_right.mp p.free h.yz
  have hv := h1.forward.into hn hW hh.1 (by simp) hy hy'
  have ht := h2.forward.into hn hW hh.2 (by simp) hy hy'
  have hz : p.Z ⊆ arena p.tips N := Finset.subset_union_right.trans Finset.subset_union_left
  have hc := p.ring.step.triangle.trans ((rail_mono p.d.board (Finset.union_subset (Finset.union_subset hv ht) hz)).trans hn.small)
  exact absurd hc (by have hh := rail_pairwise p.d.board p.ring.t2 p.ring.t5;unfold tips at *;omega)

lemma Zavoid (h1 : Runway p.d.board p.Z p.I D) (h2 : Runway p.d.board p.Z p.U F) :
    {x,y,w} ∉ D ∨ {x,y,w} ∉ F := by
  by_contra! hh
  obtain ⟨N,hn⟩ := rail_exists p.d.board p.tips
  have hZ : p.Z ⊆ arena p.tips N := Finset.subset_union_right.trans Finset.subset_union_left
  have hx : x ∈ arena p.tips N := Finset.mem_union_left _ h.xt
  have hx' : x ∉ p.Z := Finset.disjoint_left.mp p.free h.xw
  have hi := h1.forward.into hn hZ hh.1 (by simp) hx hx'
  have hu := h2.forward.into hn hZ hh.2 (by simp) hx hx'
  have hw : p.W ⊆ arena p.tips N := Finset.subset_union_left.trans Finset.subset_union_left
  have hc := p.ring.triangle.trans ((rail_mono p.d.board (Finset.union_subset (Finset.union_subset hu hw) hi)).trans hn.small)
  exact absurd hc (by have hh := rail_pairwise p.d.board p.ring.t2 p.ring.t5;unfold tips at *;omega)
end Nip

end Fleet
end Liu757


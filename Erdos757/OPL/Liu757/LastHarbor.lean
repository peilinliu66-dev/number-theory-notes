module

public import OPL.Liu757.TripletRide

@[expose] public section

/-!
# Common-triple geometry and the last rank contradiction
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Quay
variable (d : Quay α)

variable [Infinite α] {h i j : Fin 7}
attribute [local irreducible] f7

open Dock

lemma twoColumns (h : d.dock.SixLegs U V W T I Z) :
    Disjoint U V ∧ Disjoint T I ∧
    Crossed d.dock.board U T I V ∧ Crossed d.dock.board T U V I := by
  refine ⟨d.farPair h.a0 h.a1,d.inner h.a3 h.a4,d.outer h.a0 h.a3 h.a4 h.a1,?_⟩
  rw [←d.mirror_board]
  exact (d.mirror.outer (h.a4.shift (p:=pilot 9) rfl) (h.a1.shift (p:=pilot 9) rfl)
    (h.a0.shift (p:=pilot 9) rfl) (h.a3.shift (p:=pilot 9) rfl)).swap

lemma turnSix (h : d.dock.SixLegs U V W T I Z) : d.rotate.dock.SixLegs I Z U V W T := by
  rw [d.rotate_eq]
  refine ⟨h.a4.shift rfl,h.a5.shift rfl,h.a0.shift rfl,h.a1.shift rfl,h.a2.shift rfl,h.a3.shift rfl,?_⟩
  unfold crowd;rw [rekey_core];exact h.tag

lemma completeRing (h : d.dock.SixLegs U V W T I Z) : GaugeRing d.dock.board U V W T I Z := by
  obtain ⟨d0,d3,c0,c3⟩ := d.twoColumns h
  obtain ⟨d4,d1,c4,c1⟩ := d.rotate.twoColumns (d.turnSix h)
  obtain ⟨d2,d5,c2,c5⟩ := d.rotate.rotate.twoColumns (d.rotate.turnSix (d.turnSix h))
  rw [d.rotate.rotate_board,d.rotate_board] at c2 c5
  rw [d.rotate_board] at c4 c1
  exact ⟨d.dock.board_fair,h.available,
    h.a0.two,h.a1.two,h.a2.two,h.a3.two,h.a4.two,h.a5.two,
    SixLegs.diff h.a0 h.a2 (by decide) h.tag,
    SixLegs.diff h.a1 h.a3 (by decide) h.tag,
    SixLegs.diff h.a2 h.a4 (by decide) h.tag,
    SixLegs.diff h.a3 h.a5 (by decide) h.tag,
    SixLegs.diff h.a4 h.a0 (by decide) h.tag,
    SixLegs.diff h.a5 h.a1 (by decide) h.tag,
    d0,d1,d2,d3,d4,d5,
    c0,c1,c2,c3,c4,c5,
    SixLegs.diff h.a0 h.a3 (by decide) h.tag,
    SixLegs.diff h.a1 h.a4 (by decide) h.tag,
    SixLegs.diff h.a2 h.a5 (by decide) h.tag,
    SixLegs.diff h.a3 h.a0 (by decide) h.tag,
    SixLegs.diff h.a4 h.a1 (by decide) h.tag,
    SixLegs.diff h.a5 h.a2 (by decide) h.tag⟩


lemma lastRank (h : d.dock.SixLegs U V W T I Z) : False := by
  have hw := (d.completeRing h).closed ⟨h.notKite,h.turn.notKite,h.turn.turn.notKite,
    h.turn.turn.turn.notKite,h.turn.turn.turn.turn.notKite,h.turn.turn.turn.turn.turn.notKite⟩
  have ht := hw.triangle.trans (rail_mono _ (Finset.union_subset
    (Finset.union_subset (d.lightLeg h.a0 d.oneYes) (d.lightLeg h.a2 d.threeYes))
    (d.lightLeg h.a4 d.twoYes)))
  rcases d.ctx.second with hf|hc
  · obtain ⟨s,J,hm⟩ := d.figureCase hf
    have hu := ht.trans (rail_small _ d.lights)
    rw [hm.lights] at hu
    have hc := Finset.card_insert_le s J
    rw [d.ctx.lin.card3 _ (d.ctx.enclosed hm.inside)] at hc
    omega
  have := d.allBlueInPlane hc
  omega

include d in
theorem impossible : False := by
  obtain ⟨_,_,_,_,_,_,h⟩ := d.six
  exact d.lastRank h


end Quay
end Liu757

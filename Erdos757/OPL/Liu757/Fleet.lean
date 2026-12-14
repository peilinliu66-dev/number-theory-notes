module

public import OPL.Liu757.NoBows

@[expose] public section

/-!
# Securing the rank-four column by an actual rekeying
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

namespace SixLegs
variable (h : d.SixLegs U V W T I Z)
include h

lemma turn : (d.rekey (pilot 2)).SixLegs V W T I Z U :=
  h.spin rfl rfl rfl rfl rfl rfl

lemma notKite : ¬ Kite U V W T I Z := by
  rintro ⟨a,b,c,r,s,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact Bows.impossible h

lemma ring (hs : d.Stopped) : Circle d.board U V W T I Z :=
  (h.gauge hs).closed ⟨h.notKite,h.turn.notKite,h.turn.turn.notKite,
    h.turn.turn.turn.notKite,h.turn.turn.turn.turn.notKite,h.turn.turn.turn.turn.turn.notKite⟩

end SixLegs
end Dock

/-- U,V as the two opposite arms being merged, T,I the two arms
at the sides of the new top, W,Z the rank-four removed pair. -/
structure Fleet (α : Type*) [DecidableEq α] where
  d : Dock α
  U : Finset α
  V : Finset α
  W : Finset α
  T : Finset α
  I : Finset α
  Z : Finset α
  hw : d.secure
  legs : d.SixLegs U V W T I Z
  pick : Fair d.board U V W T I Z

namespace Dock
variable {d : Dock α}
lemma fleet (hw : d.secure) : Nonempty (Fleet α) := by
  obtain ⟨U,V,W,T,I,Z,h⟩ := six_of hw
  have hf := (h.ring (impasse hw)).choose
  rcases hf with hh|hh|hh|hh|hh|hh
  · exact ⟨⟨_,_,_,_,_,_,_,hw,h,hh⟩⟩
  · exact ⟨⟨_,_,_,_,_,_,_,rekey_secure (hw) (pilot 2),h.turn,by simp only [rekey_board];exact hh⟩⟩
  · exact ⟨⟨_,_,_,_,_,_,_,rekey_secure (rekey_secure (hw) (pilot 2)) (pilot 2),h.turn.turn,by simp only [rekey_board];exact hh⟩⟩
  · exact ⟨⟨_,_,_,_,_,_,_,rekey_secure (rekey_secure (rekey_secure (hw) (pilot 2)) (pilot 2)) (pilot 2),h.turn.turn.turn,by simp only [rekey_board];exact hh⟩⟩
  · exact ⟨⟨_,_,_,_,_,_,_,rekey_secure (rekey_secure (rekey_secure (rekey_secure (hw) (pilot 2)) (pilot 2)) (pilot 2)) (pilot 2),h.turn.turn.turn.turn,by simp only [rekey_board];exact hh⟩⟩
  · exact ⟨⟨_,_,_,_,_,_,_,rekey_secure (rekey_secure (rekey_secure (rekey_secure (rekey_secure (hw) (pilot 2)) (pilot 2)) (pilot 2)) (pilot 2)) (pilot 2),h.turn.turn.turn.turn.turn,by simp only [rekey_board];exact hh⟩⟩
end Dock

namespace Fleet
variable (p : Fleet α)
attribute [local irreducible] f7

lemma ring : Circle p.d.board p.U p.V p.W p.T p.I p.Z :=
  p.legs.ring (Dock.impasse p.hw)

lemma free : Disjoint p.W p.Z := by
  have hh := p.pick.h4
  have hu := rail_small p.d.board (p.W ∪ p.Z)
  have hi := Finset.card_union_add_card_inter p.W p.Z
  have := p.ring.t2
  have := p.ring.t5
  exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))

end Fleet
end Liu757

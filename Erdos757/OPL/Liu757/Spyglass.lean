module

public import OPL.Liu757.Embank

@[expose] public section

/-!
# Reversal of the first two columns without changing the distinguished rail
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
set_option maxHeartbeats 880000 in
def mirror : Quay α where
  O := d.O
  E := d.E
  Q := d.Q
  Z := d.Z
  B := d.B
  ρ := d.ρ ∘ (pilot 9).π
  inj := d.inj.comp (pilot 9).inj
  ctx := by rw [← print_comp,(pilot 9).keep];exact d.ctx
  mark := by
    change d.Z = {d.ρ 3,d.ρ 1,d.ρ 5}
    rw [d.mark]
    ext i
    simp only [Finset.mem_insert,Finset.mem_singleton];tauto

lemma mirror_eq : d.mirror.dock = d.dock.rekey (pilot 9) := rfl
lemma mirror_board : d.mirror.dock.board = d.dock.board := d.dock.rekey_board (pilot 9)
lemma rotate_eq : d.rotate.dock = d.dock.rekey Trio.turn := rfl
lemma rotate_board : d.rotate.dock.board = d.dock.board := d.dock.rekey_board Trio.turn

lemma farPair (ha : d.dock.Leg 1 U) (hb : d.dock.Leg 4 V) : Disjoint U V :=
  (d.distance (d.arms ha.arm hb.arm)).mono (Finset.subset_insert ..) (Finset.subset_insert ..)

lemma inner (ha : d.dock.Leg 2 V) (hb : d.dock.Leg 3 W) : Disjoint V W :=
  (d.mirror.farPair (hb.shift (p:=pilot 9) rfl) (ha.shift (p:=pilot 9) rfl)).symm

end Quay
end Liu757

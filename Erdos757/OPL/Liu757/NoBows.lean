module

public import OPL.Liu757.Ships

@[expose] public section

/-!
# Eliminating the complete two by three exterior pattern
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

open Vault

namespace Bows
variable (h : d.Bows u x y v z)

open Vault
variable (hp : Reduces (d.sails u x y v z) P)

include h hp

lemma billow :
    6 * pot (d.chalk u x y v z) (total P) =
    (∑ D ∈ P, d.drift P u x y v z D) +
      2 * (∑ D ∈ P, d.drops P {x,y} {u,v,z} D : ℕ) := by
  simp only [drift,Finset.sum_sub_distrib,← Finset.mul_sum,Nat.cast_sum,hp.toPacking.pot]
  omega

lemma shipsOnly : berth P {x,y} {u,v,z} = ∅ := by
  let U : Finset α := {x,y}
  let V : Finset α := {u,v,z}
  let w := d.drift P u x y v z
  have hd : (∑ D ∈ berth P U V, w D) ≤ 3 * (assignments d.E (berth P U V) : ℤ) := by
    dsimp only [assignments]
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro D hh
    exact h.native hp (berth_sub _ _ _ hh) ((sub_total hh).trans (hull_berth ..))
  have hv := Finset.sum_le_sum (s:=ship P U V) (fun D hh => (h.cap hp (Finset.mem_sdiff.mp hh).1).1)
  rw [Finset.sum_const,nsmul_eq_mul] at hv
  have hr := Finset.sum_sdiff (berth_sub P U V) (f:=w)
  change (∑ D ∈ ship P U V, w D) + ∑ D ∈ berth P U V, w D = ∑ D ∈ P, w D at hr
  have hsz := ship_le hp.toPacking U V
  have hi := h.high hp
  have hj := h.sumDrops hp
  have hk := h.billow hp
  rcases (berth P U V).eq_empty_or_nonempty with ha|hb
  · exact ha
  have hlt := h.limited hp hb
  dsimp only [w,U,V] at hd hv hr hsz
  split at hlt <;> omega

lemma noSurvivors : False := by
  have hi := h.high hp
  have hj := h.sumDrops hp
  have hk := h.billow hp
  have hsz := ship_le hp.toPacking ({x,y} : Finset α) {u,v,z}
  rw [ship,h.shipsOnly hp,Finset.sdiff_empty] at hsz
  have hi' : ∀ D ∈ P, pot (d.chalk u x y v z) D ≤ 2 := by
    intro D hd
    have hv := Finset.sum_le_sum (s:=P.erase D) (fun B hb => (h.cap hp (Finset.mem_erase.mp hb).2).1)
    rw [Finset.sum_const,nsmul_eq_mul] at hv
    have hr := Finset.add_sum_erase P (d.drift P u x y v z) hd
    have := Finset.card_erase_add_one hd
    exact (h.cap hp hd).2 (by omega)
  have hh := Finset.sum_le_sum hi'
  rw [Finset.sum_const,nsmul_eq_mul,←hp.toPacking.pot] at hh
  omega

omit hp in
theorem impossible : False := by
  obtain ⟨P,hp⟩ := h.admiss.clean.reduce
  exact h.noSurvivors hp

end Bows
end Dock
end Liu757

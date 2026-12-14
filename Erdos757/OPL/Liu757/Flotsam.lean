module

public import OPL.Liu757.CrossMast

@[expose] public section

/-!
# The erasure ledger allows old rows to equal new constraints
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

abbrev hull (P : Collection α) (U V : Finset α) := ((total P).erase U).erase V
abbrev cuts (d : Dock α) (P : Collection α) (U V : Finset α) := d.sand \ hull P U V
abbrev ashes (d : Dock α) (P : Collection α) (U V : Finset α) := (d.cuts P U V).card

lemma fee_erase (O : Family α) (ha : e ∈ A ↔ e ∈ total P) :
    bill O (A.erase e) + fee O e = bill O A + fee O e * lost e P := by
  by_cases he : e ∈ A
  · rw [lost_eq.mpr (ha.mp he),Nat.mul_zero,Nat.add_zero]
    exact Finset.sum_erase_add _ _ he
  rw [lost_one.mpr (mt ha.mpr he),Nat.mul_one,Finset.erase_eq_of_notMem he]

namespace Bows
variable (h : d.Bows u x y v z)

open Vault
variable (hp : Reduces (d.sails u x y v z) P)

include h hp

lemma hull_sub : hull P {x,y} {u,v,z} ⊆ d.sand := by
  intro e he
  obtain ⟨hne,hg⟩ := Finset.mem_erase.mp he
  obtain ⟨hne',ht⟩ := Finset.mem_erase.mp hg
  exact (Finset.mem_insert.mp ((Finset.mem_insert.mp (hp.sub ht)).resolve_left hne')).resolve_left hne

omit hp in
lemma rate (hs : D ⊆ hull P {x,y} {u,v,z}) : bill (d.chalk u x y v z) D = bill d.O D := by
  apply bill_agree
  intro e he
  have he' := hs he
  simp only [chalk,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton] 
  simp only [hull,Finset.mem_erase] at he'
  tauto

lemma high : 5 + 2 * (d.ashes P {x,y} {u,v,z} : ℤ) +
    4 * lost ({x,y} : Finset α) P + 3 * lost ({u,v,z} : Finset α) P ≤
    pot (d.chalk u x y v z) (total P) := by
  have hf := fee_erase (d.chalk u x y v z) (P:=P) (A:=total P) (e:={x,y}) Iff.rfl
  have hg := fee_erase (d.chalk u x y v z) (P:=P) (A:=(total P).erase {x,y})
    (e:={u,v,z}) (by simp [h.apart.symm])
  rw [fee_pair _ h.sizes.1] at hf
  rw [fee_mark h.sizes.2.1 (by simp [chalk]),h.rate (Finset.Subset.refl (hull P {x,y} {u,v,z}))] at hg
  have hl := bill_lower d.O d.crowd
  rw [h.eleven] at hl
  have hx := bill_diff d.O (show d.sand ⊆ d.E from del_subset ..)
  rw [show d.E \ d.sand = d.crowd from inc_del ..] at hx
  have hq := bill_diff d.O (h.hull_sub hp)
  have hi := bill_lower d.O (d.cuts P {x,y} {u,v,z})
  obtain ⟨T,ht⟩ := h.admiss.clean.opt
  have ht' := h.rescue ht.1
  rw [ht.2,←hp.same] at ht'
  have hu := Finset.card_le_card ((verts_mono hp.sub).trans h.far)
  have hn := Finset.card_sdiff_add_card_eq_card (verts_mono d.inside)
  rw [d.seven] at hn
  have hm := d.src.high
  unfold pot potOn at hm ⊢
  unfold ashes
  unfold cuts at hi ⊢
  omega

end Bows
end Dock
end Liu757

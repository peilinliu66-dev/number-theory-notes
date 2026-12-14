module

public import OPL.Liu757.OffsetBuoy

@[expose] public section

/-!
# Uniform local price; A and V are charged separately even on the same piece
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


def special (Q D : Family α) (f : Finset α) : ℤ := if f ∈ D ∩ Q then 6 else 0

lemma special_ge (Q D : Family α) (f : Finset α) : 0 ≤ special Q D f := by
  unfold special;split <;> decide

lemma weighted (hs : D ⊆ M) (hd : p.Gate D) (hf : p.Floats Q M G D f)
    (hg : Good Q D) (he : e = p.left ∨ e = p.right) (hred : e ∉ Q)
    (hx : e ∈ D → excess Q D ≤ 2) (ht : p.d.top ∈ D) :
    debit Q M G p.d.core D ≤ 6 + (if e ∈ D then 0 else 6) + special Q D f := by
  have h0 := special_ge Q D f
  have hb : excess Q D ≤ 2 ∨ (pot Q D = 2 ∧ L Q D = 0) := hg.bound.imp_right (fun h => ⟨h.1,h.2.1⟩)
  have hc : ((if f ∈ D ∩ Q then 6 else 0 : ℕ) : ℤ) = special Q D f := by
    unfold special;split <;> rfl
  by_cases hm : ∃ L ∈ layout Q D, p.d.point ∈ L
  · obtain ⟨R,hi,hz⟩ := hm
    have ha := p.roll_cargo hs hd ((chosen Q D).1.mono (Finset.erase_subset R _))
      (fun _ hj => (chosen_scored (Finset.mem_of_mem_erase hj)).2) hf (by
        intro I hj hI _
        obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
        exact Finset.disjoint_left.mp ((chosen Q D).1.disj hj hi hne) hI hz)
    have heq : credit D R + score D ((layout Q D).erase R) = L Q D :=
      Finset.add_sum_erase _ _ hi
    have hsc := chosen_scored hi
    have := hsc.live
    have := hsc.1.max_credit
    by_cases h : e ∈ D
    · rw [ite_eq_left h]
      have hni : credit D R ≠ 2 := by
        obtain ⟨a,hon,rfl⟩ := hsc.1.frame
        exact not_intact hon hred h (p.needle he) hz
      have hne : excess Q D ≠ 2 := fun hh => hni ((hg.tight hh hsc.live).intact R hsc).2
      have := hx h
      unfold debit excess at *
      omega
    rw [ite_eq_right h]
    unfold debit excess at *
    omega
  have ha := p.roll_cargo hs hd (chosen Q D).1 (chosen Q D).2.1 hf
    (fun I hi hI => (hm ⟨I,hi,hI⟩).elim)
  change 3 * L Q D ≤ _ at ha
  split
  · next h => have := hx h;unfold debit excess at *;omega
  unfold debit excess at *
  omega

lemma ballast (hs : D ⊆ M) (hd : p.Gate D) (hf : p.Floats Q M G D f)
    (ht : p.d.top ∉ D) :
    3 * L Q D ≤ 2 * tally M G p.d.core D + special Q D f := by
  have ha := p.roll_cargo hs hd (chosen Q D).1 (chosen Q D).2.1 hf (fun _ _ _ => ht)
  change 3 * L Q D ≤ _ at ha
  have hc : ((if f ∈ D ∩ Q then 6 else 0 : ℕ) : ℤ) = special Q D f := by
    unfold special;split <;> rfl
  omega

lemma ballast_rate (hs : D ⊆ M) (hd : p.Gate D) (hf : p.Floats Q M G D f)
    (ht : p.d.top ∉ D) (hx : excess Q D ≤ 2) :
    debit Q M G p.d.core D ≤ 6 + special Q D f := by
  have := p.ballast hs hd hf ht
  unfold debit excess at *
  omega

end Fleet
end Liu757


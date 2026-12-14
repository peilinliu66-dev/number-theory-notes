module

public import OPL.Liu757.HarbourDue

@[expose] public section

/-!
# Subtracting a strict unit on the shortened row, even in the hub piece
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


lemma spikeCargo (hs : D ⊆ M) (hd : p.Gate D) (hk : Spike Q M G p.d.core f) (hfd : f ∈ D)
    (hh : Layout Q D H) (hpos : ∀ I ∈ H, 0 < credit D I) (hf : p.Floats Q M G D f)
    (hm : ∀ I ∈ H, p.d.point ∈ I → p.d.top ∉ D) :
    3 * score D H < 2 * tally M G p.d.core D := by
  apply spike_roll hs hfd hk hh
  intro L hi
  refine ⟨hpos _ hi,?_⟩
  obtain ⟨a,ha,rfl⟩ := (hh.fits _ hi).frame
  rcases hf _ ha with h|h|h
  · exact (hm _ hi (p.mooringPoint hd ha h) (ha.sub h)).elim
  · exact (hk.red (Finset.mem_inter.mp (ha h)).2).elim
  exact h

lemma sting (hs : D ⊆ M) (hd : p.Gate D) (hf : p.Floats Q M G D f)
    (hg : Good Q D) (he : e = p.left ∨ e = p.right) (hred : e ∉ Q)
    (hx : excess Q D ≤ 2) (hk : Spike Q M G p.d.core f) (hfd : f ∈ D) :
    debit Q M G p.d.core D < 6 + (if e ∈ D ∨ p.d.top ∉ D then 0 else 6) := by
  by_cases ht : p.d.top ∈ D
  swap
  · have ha := p.spikeCargo hs hd hk hfd (chosen Q D).1 (chosen Q D).2.1 hf (fun _ _ _ => ht)
    change 3 * L Q D < _ at ha
    unfold debit excess at *
    split <;> omega
  simp only [ht,not_true_eq_false,or_false]
  by_cases hm : ∃ L ∈ layout Q D, p.d.point ∈ L
  · obtain ⟨R,hi,hz⟩ := hm
    have ha := p.spikeCargo hs hd hk hfd ((chosen Q D).1.mono (Finset.erase_subset R _))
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
      unfold debit excess at *
      omega
    rw [ite_eq_right h]
    unfold debit excess at *
    omega
  have ha := p.spikeCargo hs hd hk hfd (chosen Q D).1 (chosen Q D).2.1 hf
    (fun I hi hI => (hm ⟨I,hi,hI⟩).elim)
  change 3 * L Q D < _ at ha
  unfold debit excess at *
  split <;> omega


end Fleet
end Liu757


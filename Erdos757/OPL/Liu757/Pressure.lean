module

public import OPL.Liu757.Congested

@[expose] public section

/-!
# Discharging by the aggregate number of seats instead of listing partitions
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


namespace Panel

variable (h : Panel O E P)
include h


lemma total_price :
    6 * pot O (total P) ≤ 2 * ((ports E (total P)).card : ℤ) + 3 * assignments E P :=
  h.sharp.total_price h.pack h.inside h.good

lemma strict (hn : (rejected E P).Nonempty) : assignments E P < (rejected E P).card :=
  h.sharp.strict_rows h.pack h.inside hn

lemma heavy (hv : (assignments E P : ℤ) < pot O (total P)) :
    ∃ B ∈ P, (seats E B : ℤ) < pot O B := by
  by_contra! hn
  rw [h.pack.pot,assignments,Nat.cast_sum] at hv
  exact hv.not_ge (Finset.sum_le_sum hn)

lemma tight (he : 6 * pot O (total P) =
      2 * ((ports E (total P)).card : ℤ) + 3 * assignments E P) (hb : B ∈ P) :
    6 * pot O B = 2 * ((ports E B).card : ℤ) + 3 * seats E B := by
  have ha := Finset.sum_eq_sum_iff_of_le
    (s:=P) (f:=fun C => 6 * pot O C)
    (g:=fun C => 2 * ((ports E C).card : ℤ) + 3 * seats E C)
    (fun _ hh => h.price hh)
  apply ha.mp _ B hb
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,←h.pack.pot,
    ←Nat.cast_sum,←Nat.cast_sum,h.pack.total_ports]
  exact he

lemma tight_seats (he : 6 * pot O (total P) =
      2 * ((ports E (total P)).card : ℤ) + 3 * assignments E P) (hb : B ∈ P) :
    seats E B = 2 := by
  have hh := h.tight he hb
  have := h.seat_bounds hb
  omega

lemma spare (hb : B ∈ P) :
    3 * assignments E P + 2 * (ports E B).card ≤
      3 * seats E B + 2 * (ports E (total P)).card := by
  have hh := Finset.sum_le_sum (s:=P.erase B) (f:=fun D => 3 * seats E D)
    (g:=fun D => 2 * (ports E D).card) (fun D hd => by
      have := h.i (Finset.mem_erase.mp hd).2
      have := h.seat_bounds (Finset.mem_erase.mp hd).2
      omega)
  rw [←Finset.mul_sum,←Finset.mul_sum] at hh
  have h₁ := Finset.sum_erase_add _ (seats E) hb
  have h₂ := Finset.sum_erase_add _ (fun D => (ports E D).card) hb
  rw [h.pack.total_ports] at h₂
  change 3 * (∑ D ∈ P, seats E D) + _ ≤ _ + 2 * (pos (E \ total P) (verts (total P))).card
  omega

lemma no_tight (hs : Saturated E P) (hn : (rejected E P).card ≤ 5)
    (hc : ∀ g ∈ rejected E P, g.card ≤ 3)
    (he : 6 * pot O (total P) = 2 * ((ports E (total P)).card : ℤ) + 3 * assignments E P) :
    pot O (total P) ≤ (assignments E P : ℤ) := by
  by_contra! hh
  obtain ⟨B,hb,hk⟩ := h.heavy hh
  have := h.capacity_tight hs hb hn hc (h.tight he hb)
  have := h.tight_seats he hb
  omega

lemma no_slack (hs : Saturated E P)
    (hi : ((rejected E P).card = 4 ∧ (ports E (total P)).card ≤ 9) ∨
      ((rejected E P).card = 5 ∧ (ports E (total P)).card ≤ 10 ∧
        ∀ g ∈ rejected E P, (g ∩ verts (total P)).card ≤ 2))
    (hc : ∀ g ∈ rejected E P, g.card ≤ 3) :
    pot O (total P) ≤ (assignments E P : ℤ) := by
  by_contra! hh
  obtain ⟨B,hb,hk⟩ := h.heavy hh
  obtain ⟨h₁,h₂⟩ := h.seat_bounds hb
  have h₃ := h.spare hb
  have h₄ : (rejected E P).card = assignments E P + 1 := hs
  have hn : (rejected E P).card ≤ 5 := by rcases hi with hi|hi <;> omega
  by_cases h1 : seats E B = 1
  · have := h.seven hs hn hb h1 (by omega)
    rcases hi with hi|hi <;> omega
  have : (ports E B).card ≤ 7 := by rcases hi with hi|hi <;> omega
  have hg := h.choke hs hb hn hc (hi.imp (fun h => h.1.le) (fun h => h.2.2)) this
  omega

end Panel

end Liu757

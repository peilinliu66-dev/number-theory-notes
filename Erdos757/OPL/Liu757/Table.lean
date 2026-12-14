module

public import OPL.Liu757.Accounting

@[expose] public section

/-!
# Finite checks for the three blocks
Positions are those of Liu's Table (2), 9 written as 0.  All
checks are kernel reductions.  The sets of size three below need
only be sufficient lists of witnesses, not exhaustive tables.
-/

namespace Liu757.Block

def ends : Finset (Fin 9) := {1,2}

def universal : Fin 3 → Finset (Fin 9)
  | 0 | 1 => {6,7,8,0}
  | 2 => {5,6,7,0}

def twins : Fin 3 → Family (Fin 9)
  | 0 => {{6,0},{7,8}}
  | 1 => {{6,7},{6,8},{6,0}}
  | 2 => {{5,0},{6,7}}

def plain : Fin 3 → Family (Fin 9)
  | 0 => {{3,4,5},{3,4,8},{3,4,0},{3,6,0},{3,7,8},{3,8,0},{4,5,6},{4,5,7}}
  | 1 => {{3,4,0},{3,5,8},{3,6,7},{3,6,8},{3,6,0},{3,8,0},{4,5,7}}
  | 2 => {{3,4,8},{3,6,8},{3,8,0},{4,5,8},{4,7,8},{5,6,8},{5,8,0},{6,7,8},{7,8,0}}

def side : Fin 3 → Fin 9 → Family (Fin 9)
  | 0, 1 => {{5,6,7},{5,6,0},{5,7,8}}
  | 0, _ => {{4,6,8},{4,6,0},{4,7,8},{4,7,0}}
  | 1, 1 => {{5,6,7},{5,6,8},{5,6,0},{5,7,8}}
  | 1, _ => {{4,6,7},{4,6,8},{4,6,0},{4,7,0}}
  | 2, 1 => {{4,5,7},{4,5,0},{4,6,7}}
  | 2, _ => {{3,5,0},{3,6,7},{3,6,0}}

def inner (t : Fin 3) := (base t).filter fun e => e ⊆ interior

def firstEnd : Fin 3 → Finset (Fin 9)
  | 0 | 1 => {1,3,4}
  | 2 => {1,8,3}

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem ends_size : ends.card = 2 := by decide +kernel
theorem end_disjoint : Disjoint ends interior := by decide +kernel
theorem end_rows : ∀ t, firstEnd t ∈ base t ∧ firstEnd t ∉ inner t := by decide +kernel
theorem leaves : ∀ t, (base t \ inner t).card = 2 ∧
    ∀ e ∈ base t, (e ∩ interior).card ≥ 2 := by decide +kernel
theorem all_ends : ∀ t, ∀ i ∈ ends, ∃ e ∈ base t, i ∈ e := by decide +kernel
theorem all_labels : ∀ t, ∀ e ∈ base t, e ⊆ interior ∪ ends := by decide +kernel
theorem twins_valid : ∀ t, ∀ T ∈ twins t,
    T.card = 2 ∧ T ⊆ universal t ∧ T ⊆ interior ∧
    ∀ e ∈ base t, (e ∩ (T ∪ ends)).Nonempty := by decide +kernel
theorem twins_exist : ∀ t, (twins t).Nonempty ∧
    ∀ i ∈ universal t, ∃ T ∈ twins t, i ∈ T := by decide +kernel
theorem twins_miss : ∀ t, ∀ T ∈ twins t, ∀ i ∈ ends,
    ∃ e ∈ base t, i ∈ e ∧ Disjoint e T ∧ e ∩ ends = {i} := by decide +kernel
theorem twins_exhaust : ∀ t, ∀ T ∈ interior.powerset,
    T.card ≤ 2 → (∀ e ∈ inner t, (e ∩ T).Nonempty) → T ∈ twins t := by decide +kernel
theorem plain_valid : ∀ t, ∀ T ∈ plain t,
    T.card = 3 ∧ T ⊆ interior ∧ ∀ e ∈ base t, (e ∩ T).Nonempty := by decide +kernel
theorem side_valid : ∀ t, ∀ i ∈ ends, ∀ T ∈ side t i,
    T.card = 3 ∧ T ⊆ interior ∧ ∀ e ∈ base t, (e ∩ insert i T).Nonempty := by decide +kernel
theorem pair_table : ∀ t, ∀ i ∈ interior, ∀ j ∈ interior,
    (∃ T ∈ plain t, i ∈ T ∧ j ∈ T) ∨
    ((i ∈ universal t ∨ j ∈ universal t) ∧
      (∃ e ∈ base t, i ∈ e ∧ j ∈ e) ∧
      (∀ T ∈ twins t, ¬(i ∈ T ∧ j ∈ T)) ∧
      (∃ u ∈ ends, ∃ T ∈ side t u, i ∈ T ∧ j ∈ T)) := by decide +kernel

theorem interior_deg : ∀ t, ∀ i ∈ interior, 2 ≤ OpenProblemsLab.HY.deg (base t) i := by
  decide +kernel

end Liu757.Block

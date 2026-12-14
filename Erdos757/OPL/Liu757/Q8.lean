module

public import OPL.Erdos757.LowerBound

@[expose] public section

/-!
# The eight-point obstruction in the progression hypergraph

This is the Q₈ row-span exclusion from Peilin Liu, *Five ninths*, §1.
The template and the arithmetic argument are Liu's; the input reduction
uses OPL / Christopher Gilson's 'ap3' and 'weakSidon'.
The nine branches are split by the middle of each of the first two
spokes. A leaf closes as soon as a forbidden relation is available.
The 3⁶ possibilities include all 95 with different middles. Cases with
the same middle on two edges are also included, not assumed away.
The proof is ordinary kernel-checked Lean, with no external oracle.
-/

namespace Liu757

open OpenProblemsLab.E757.LowerBound

def Q8Free {α : Type*} [DecidableEq α] (E : Finset (Finset α)) : Prop :=
  ∀ g : Fin 8 → α, Function.Injective g →
    ¬ (({g 6, g 0, g 1} : Finset α) ∈ E ∧ ({g 7, g 1, g 2} : Finset α) ∈ E ∧
      ({g 6, g 2, g 3} : Finset α) ∈ E ∧ ({g 7, g 3, g 4} : Finset α) ∈ E ∧
      ({g 6, g 4, g 5} : Finset α) ∈ E ∧ ({g 7, g 5, g 0} : Finset α) ∈ E)

set_option maxHeartbeats 15000000
set_option Elab.async false
set_option linter.unusedVariables false

private def Weak8 (g : Fin 8 → ℝ) : Prop :=
  ∀ a b c d : Fin 8, a ≠ b → c ≠ d → a ≠ c → a ≠ d → g a + g b = g c + g d → False

private lemma q8case00 (g : Fin 8 → ℝ) (hg : Function.Injective g) (hws : Weak8 g)
    (h1 : 2 * g 6 = g 0 + g 1)
    (h2 : 2 * g 6 = g 2 + g 3)
    (h3 : 2 * g 6 = g 4 + g 5 ∨ 2 * g 4 = g 6 + g 5 ∨ 2 * g 5 = g 6 + g 4)
    (h4 : 2 * g 7 = g 1 + g 2 ∨ 2 * g 1 = g 7 + g 2 ∨ 2 * g 2 = g 7 + g 1)
    (h5 : 2 * g 7 = g 3 + g 4 ∨ 2 * g 3 = g 7 + g 4 ∨ 2 * g 4 = g 7 + g 3)
    (h6 : 2 * g 7 = g 5 + g 0 ∨ 2 * g 5 = g 7 + g 0 ∨ 2 * g 0 = g 7 + g 5) : False := by
  exact hws 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h2)

private lemma q8case01 (g : Fin 8 → ℝ) (hg : Function.Injective g) (hws : Weak8 g)
    (h1 : 2 * g 6 = g 0 + g 1)
    (h2 : 2 * g 2 = g 6 + g 3)
    (h3 : 2 * g 6 = g 4 + g 5 ∨ 2 * g 4 = g 6 + g 5 ∨ 2 * g 5 = g 6 + g 4)
    (h4 : 2 * g 7 = g 1 + g 2 ∨ 2 * g 1 = g 7 + g 2 ∨ 2 * g 2 = g 7 + g 1)
    (h5 : 2 * g 7 = g 3 + g 4 ∨ 2 * g 3 = g 7 + g 4 ∨ 2 * g 4 = g 7 + g 3)
    (h6 : 2 * g 7 = g 5 + g 0 ∨ 2 * g 5 = g 7 + g 0 ∨ 2 * g 0 = g 7 + g 5) : False := by
  rcases h3 with h3 | h3 | h3
  · exact hws 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h3)
  · rcases h4 with h4 | h4 | h4
    · rcases h5 with h5 | h5 | h5
      · exact hws 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h4 + (1) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 3) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 + (1/3) * h6)
        · exact hws 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hws 0 1 3 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 + (1/3) * h6)
      · exact hws 3 7 5 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1) * h3 + (-1) * h5)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 3) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 2) (by linear_combination (-1/15) * h1 + (-4/15) * h2 + (2/15) * h3 + (7/15) * h4 + (4/15) * h5 + (1/15) * h6)
        · exact hws 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 + (1/3) * h6)
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 4 2 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hws 0 7 2 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 3) (by linear_combination (2/9) * h1 + (5/9) * h2 + (-1/9) * h3 + (1/9) * h4 + (-2/9) * h5 + (1/9) * h6)
      · exact hws 0 5 1 2 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (-1) * h2 + (-1) * h3 + (-1) * h4 + (1) * h5)
    · exact hws 0 3 6 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (-1) * h2 + (1) * h4)
  · rcases h4 with h4 | h4 | h4
    · rcases h5 with h5 | h5 | h5
      · exact hws 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h4 + (1) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 2 6 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 + (-2/3) * h6)
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 3) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 2) (by linear_combination (-1/9) * h1 + (-4/9) * h2 + (2/9) * h3 + (1/9) * h4 + (-2/9) * h5 + (4/9) * h6)
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 2 4 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 + (-2/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 2) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (4/3) * h3 + (-1/3) * h4 + (2/3) * h5 + (-4/3) * h6)
        · exact hws 0 2 4 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (2/3) * h6)
    · rcases h5 with h5 | h5 | h5
      · exact hws 2 4 5 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/2) * h2 + (-1/2) * h3 + (-1/2) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 3 1 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 + (-2/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 3) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hws 0 1 3 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 + (2/3) * h6)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 5) (by linear_combination (-1/9) * h1 + (2/9) * h2 + (-4/9) * h3 + (4/9) * h4 + (-2/9) * h5 + (1/9) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 4) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hws 0 1 4 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 + (2/3) * h6)
    · exact hws 0 3 6 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (-1) * h2 + (1) * h4)

private lemma q8case02 (g : Fin 8 → ℝ) (hg : Function.Injective g) (hws : Weak8 g)
    (h1 : 2 * g 6 = g 0 + g 1)
    (h2 : 2 * g 3 = g 6 + g 2)
    (h3 : 2 * g 6 = g 4 + g 5 ∨ 2 * g 4 = g 6 + g 5 ∨ 2 * g 5 = g 6 + g 4)
    (h4 : 2 * g 7 = g 1 + g 2 ∨ 2 * g 1 = g 7 + g 2 ∨ 2 * g 2 = g 7 + g 1)
    (h5 : 2 * g 7 = g 3 + g 4 ∨ 2 * g 3 = g 7 + g 4 ∨ 2 * g 4 = g 7 + g 3)
    (h6 : 2 * g 7 = g 5 + g 0 ∨ 2 * g 5 = g 7 + g 0 ∨ 2 * g 0 = g 7 + g 5) : False := by
  rcases h3 with h3 | h3 | h3
  · exact hws 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h3)
  · rcases h4 with h4 | h4 | h4
    · rcases h5 with h5 | h5 | h5
      · exact hws 0 4 3 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (-1) * h2 + (1) * h4 + (-1) * h5)
      · exact hws 0 2 5 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (-2) * h2 + (1) * h3 + (1) * h4 + (2) * h5)
      · exact hws 2 7 3 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (1) * h3 + (-1) * h5)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 2) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 + (-1/3) * h6)
        · exact hws 0 1 5 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 + (-2/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 4) (by linear_combination (-1/6) * h1 + (1/12) * h2 + (-5/12) * h3 + (-1/12) * h4 + (1/6) * h5 + (5/12) * h6)
      · exact hws 2 4 5 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (1) * h3 + (1) * h5)
      · exact hws 2 7 3 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (1) * h3 + (-1) * h5)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 2) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 + (1/3) * h6)
        · exact hg.ne (by decide : (6 : Fin 8) ≠ 7) (by linear_combination (1/6) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-1/6) * h4 + (-2/3) * h5 + (-1/6) * h6)
        · exact hws 0 1 2 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 + (1/3) * h6)
      · exact hws 1 4 2 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (1) * h3 + (-1) * h4 + (1) * h5)
      · exact hws 2 7 3 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (1) * h3 + (-1) * h5)
  · rcases h4 with h4 | h4 | h4
    · rcases h5 with h5 | h5 | h5
      · exact hws 0 4 3 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (-1) * h2 + (1) * h4 + (-1) * h5)
      · exact hws 0 7 4 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (-1) * h2 + (1) * h4 + (1) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 4) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 + (-2/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 1) (by linear_combination (5/3) * h1 + (2/3) * h2 + (8/3) * h3 + (-2/3) * h4 + (4/3) * h5 + (-8/3) * h6)
        · exact hws 0 3 4 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (2/3) * h6)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 1 3 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 + (-2/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 4) (by linear_combination (2/3) * h1 + (-1/3) * h2 + (5/3) * h3 + (1/3) * h4 + (-2/3) * h5 + (-5/3) * h6)
        · exact hws 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 + (2/3) * h6)
      · exact hws 0 2 5 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (-1/2) * h2 + (-1/2) * h3 + (-1/2) * h4 + (1/2) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 1 4 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 + (-2/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 4) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 + (1/3) * h6)
        · exact hg.ne (by decide : (4 : Fin 8) ≠ 5) (by linear_combination (-2/9) * h1 + (1/9) * h2 + (-5/9) * h3 + (-1/9) * h4 + (2/9) * h5 + (-1/9) * h6)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 5) (by linear_combination (-2/9) * h1 + (4/9) * h2 + (-8/9) * h3 + (2/9) * h4 + (8/9) * h5 + (-7/9) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 5) (by linear_combination (1/6) * h1 + (-1/3) * h2 + (2/3) * h3 + (-1/6) * h4 + (-2/3) * h5 + (-7/6) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 5) (by linear_combination (-1/15) * h1 + (2/15) * h2 + (-4/15) * h3 + (1/15) * h4 + (4/15) * h5 + (7/15) * h6)
      · exact hws 1 6 2 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (-1) * h4 + (1) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 + (-2/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 3) (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (2/3) * h6)
        · exact hws 0 2 4 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 + (1/3) * h6)

private lemma q8case10 (g : Fin 8 → ℝ) (hg : Function.Injective g) (hws : Weak8 g)
    (h1 : 2 * g 0 = g 6 + g 1)
    (h2 : 2 * g 6 = g 2 + g 3)
    (h3 : 2 * g 6 = g 4 + g 5 ∨ 2 * g 4 = g 6 + g 5 ∨ 2 * g 5 = g 6 + g 4)
    (h4 : 2 * g 7 = g 1 + g 2 ∨ 2 * g 1 = g 7 + g 2 ∨ 2 * g 2 = g 7 + g 1)
    (h5 : 2 * g 7 = g 3 + g 4 ∨ 2 * g 3 = g 7 + g 4 ∨ 2 * g 4 = g 7 + g 3)
    (h6 : 2 * g 7 = g 5 + g 0 ∨ 2 * g 5 = g 7 + g 0 ∨ 2 * g 0 = g 7 + g 5) : False := by
  rcases h3 with h3 | h3 | h3
  · exact hws 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (1) * h3)
  · rcases h4 with h4 | h4 | h4
    · rcases h5 with h5 | h5 | h5
      · exact hws 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h4 + (1) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (3 : Fin 8) ≠ 5) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 + (2/3) * h6)
        · exact hws 0 2 4 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (3 : Fin 8) ≠ 4) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 + (1/3) * h6)
      · exact hws 1 6 5 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1) * h2 + (1) * h3 + (-1) * h4 + (-1) * h5)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 1) (by linear_combination (5/9) * h1 + (2/9) * h2 + (-1/9) * h3 + (-2/9) * h4 + (-2/9) * h5 + (1/9) * h6)
        · exact hws 0 4 1 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 4) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 + (1/3) * h6)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 1) (by linear_combination (7/15) * h1 + (4/15) * h2 + (1/15) * h3 + (-4/15) * h4 + (2/15) * h5 + (-1/15) * h6)
        · exact hws 0 1 4 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 3) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 + (1/3) * h6)
      · exact hws 1 3 4 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/2) * h2 + (1/2) * h4 + (-1/2) * h5)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 + (-1/3) * h6)
        · exact hws 0 3 4 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 2) (by linear_combination (5/12) * h1 + (1/6) * h2 + (-1/12) * h3 + (-5/12) * h4 + (-1/6) * h5 + (1/12) * h6)
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 3 2 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (4 : Fin 8) ≠ 5) (by linear_combination (-1/9) * h1 + (2/9) * h2 + (5/9) * h3 + (1/9) * h4 + (1/9) * h5 + (-2/9) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 4) (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (2/3) * h6)
      · exact hws 1 5 2 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (-1) * h3 + (-1) * h4 + (1) * h5)
  · rcases h4 with h4 | h4 | h4
    · rcases h5 with h5 | h5 | h5
      · exact hws 0 2 5 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/2) * h1 + (-1/2) * h2 + (-1/2) * h3 + (-1/2) * h4 + (1/2) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (3 : Fin 8) ≠ 4) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 + (2/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 3) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 3) (by linear_combination (-4/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 + (4/3) * h6)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (3 : Fin 8) ≠ 4) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 + (-2/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 4) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 2) (by linear_combination (-8/3) * h1 + (-2/3) * h2 + (4/3) * h3 + (5/3) * h4 + (2/3) * h5 + (8/3) * h6)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 2) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 + (2/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 1) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 5) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 + (1/3) * h6)
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 3 5 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 + (1/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 1) (by linear_combination (5/9) * h1 + (2/9) * h2 + (-1/9) * h3 + (-2/9) * h4 + (1/9) * h5 + (1/9) * h6)
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 3) (by linear_combination (-4/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (-2/3) * h5 + (4/3) * h6)
      · exact hws 1 3 4 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/2) * h2 + (1/2) * h4 + (-1/2) * h5)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 2) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 + (-2/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 2) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 5) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 + (1/3) * h6)
      · exact hws 0 3 2 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/2) * h1 + (-1/2) * h3 + (-1/2) * h4 + (1/2) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 3 5 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 3) (by linear_combination (-2/3) * h1 + (1/3) * h2 + (4/3) * h3 + (2/3) * h4 + (2/3) * h5 + (-4/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 2) (by linear_combination (-4/9) * h1 + (-1/9) * h2 + (2/9) * h3 + (-5/9) * h4 + (1/9) * h5 + (4/9) * h6)

private lemma q8case11 (g : Fin 8 → ℝ) (hg : Function.Injective g) (hws : Weak8 g)
    (h1 : 2 * g 0 = g 6 + g 1)
    (h2 : 2 * g 2 = g 6 + g 3)
    (h3 : 2 * g 6 = g 4 + g 5 ∨ 2 * g 4 = g 6 + g 5 ∨ 2 * g 5 = g 6 + g 4)
    (h4 : 2 * g 7 = g 1 + g 2 ∨ 2 * g 1 = g 7 + g 2 ∨ 2 * g 2 = g 7 + g 1)
    (h5 : 2 * g 7 = g 3 + g 4 ∨ 2 * g 3 = g 7 + g 4 ∨ 2 * g 4 = g 7 + g 3)
    (h6 : 2 * g 7 = g 5 + g 0 ∨ 2 * g 5 = g 7 + g 0 ∨ 2 * g 0 = g 7 + g 5) : False := by
  rcases h3 with h3 | h3 | h3
  · rcases h4 with h4 | h4 | h4
    · rcases h5 with h5 | h5 | h5
      · exact hws 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h4 + (1) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 5) (by linear_combination (8/9) * h1 + (-4/9) * h2 + (2/9) * h3 + (-8/9) * h4 + (-2/9) * h5 + (7/9) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 5) (by linear_combination (4/15) * h1 + (-2/15) * h2 + (1/15) * h3 + (-4/15) * h4 + (-1/15) * h5 + (-7/15) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 5) (by linear_combination (-2/3) * h1 + (1/3) * h2 + (-1/6) * h3 + (2/3) * h4 + (1/6) * h5 + (7/6) * h6)
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 2 4 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hws 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (2/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 + (1/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 5) (by linear_combination (-5/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (-1/3) * h5 + (5/3) * h6)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 5) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 + (2/3) * h6)
        · exact hws 0 1 5 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 2) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 + (1/3) * h6)
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 1 3 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hws 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 2) (by linear_combination (2/3) * h1 + (-1/3) * h2 + (1/6) * h3 + (1/3) * h4 + (-1/6) * h5 + (-1/6) * h6)
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 1 4 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 1) (by linear_combination (5/9) * h1 + (-1/9) * h2 + (2/9) * h3 + (-2/9) * h4 + (1/9) * h5 + (1/9) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 4) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
    · exact hws 1 7 3 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1) * h2 + (-1) * h4)
  · rcases h4 with h4 | h4 | h4
    · rcases h5 with h5 | h5 | h5
      · exact hws 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h4 + (1) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 3) (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 + (1/3) * h6)
        · exact hws 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 4) (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 + (1/3) * h6)
      · exact hws 3 7 5 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1) * h3 + (-1) * h5)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 4) (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (-1/3) * h5 + (2/3) * h6)
        · exact hws 0 1 4 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 2) (by linear_combination (1/9) * h1 + (-2/9) * h2 + (1/9) * h3 + (5/9) * h4 + (2/9) * h5 + (-1/9) * h6)
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 2 4 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 + (1/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 2) (by linear_combination (10/21) * h1 + (-8/21) * h2 + (-2/21) * h3 + (5/21) * h4 + (-4/21) * h5 + (-1/21) * h6)
        · exact hws 1 2 4 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 + (1/3) * h6)
      · exact hws 3 7 5 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1) * h3 + (-1) * h5)
    · exact hws 1 7 3 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1) * h2 + (-1) * h4)
  · rcases h4 with h4 | h4 | h4
    · rcases h5 with h5 | h5 | h5
      · exact hws 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h4 + (1) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 2) (by linear_combination (2/3) * h1 + (-4/3) * h2 + (2/3) * h3 + (-5/3) * h4 + (-2/3) * h5 + (4/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 2) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 5) (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 + (1/3) * h6)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 4) (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 + (-2/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 2) (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (4/3) * h3 + (-1/3) * h4 + (2/3) * h5 + (-4/3) * h6)
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 5) (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
    · rcases h5 with h5 | h5 | h5
      · exact hws 2 4 5 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/2) * h2 + (-1/2) * h3 + (-1/2) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 2) (by linear_combination (1/9) * h1 + (-2/9) * h2 + (1/9) * h3 + (5/9) * h4 + (-1/9) * h5 + (2/9) * h6)
        · exact hws 0 1 3 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 3) (by linear_combination (-2/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (2/3) * h6)
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 1 5 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 2) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 + (-2/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 5) (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
    · exact hws 1 7 3 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1) * h2 + (-1) * h4)

private lemma q8case12 (g : Fin 8 → ℝ) (hg : Function.Injective g) (hws : Weak8 g)
    (h1 : 2 * g 0 = g 6 + g 1)
    (h2 : 2 * g 3 = g 6 + g 2)
    (h3 : 2 * g 6 = g 4 + g 5 ∨ 2 * g 4 = g 6 + g 5 ∨ 2 * g 5 = g 6 + g 4)
    (h4 : 2 * g 7 = g 1 + g 2 ∨ 2 * g 1 = g 7 + g 2 ∨ 2 * g 2 = g 7 + g 1)
    (h5 : 2 * g 7 = g 3 + g 4 ∨ 2 * g 3 = g 7 + g 4 ∨ 2 * g 4 = g 7 + g 3)
    (h6 : 2 * g 7 = g 5 + g 0 ∨ 2 * g 5 = g 7 + g 0 ∨ 2 * g 0 = g 7 + g 5) : False := by
  rcases h3 with h3 | h3 | h3
  · rcases h4 with h4 | h4 | h4
    · exact hws 0 2 3 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/2) * h1 + (-1/2) * h2 + (-1/2) * h4)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 + (-1/3) * h6)
        · exact hws 0 3 1 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 3) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 + (1/3) * h6)
      · exact hws 2 5 6 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (-1) * h3 + (1) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 4) (by linear_combination (4/9) * h1 + (-2/9) * h2 + (1/9) * h3 + (2/9) * h4 + (-4/9) * h5 + (-1/9) * h6)
        · exact hws 0 1 3 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 4) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 + (1/3) * h6)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 2 1 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 2) (by linear_combination (5/9) * h1 + (-1/9) * h2 + (2/9) * h3 + (-5/9) * h4 + (-2/9) * h5 + (1/9) * h6)
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 3) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 + (1/3) * h6)
      · exact hws 1 5 2 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (-1) * h3 + (-1) * h4 + (1) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 3 1 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (2/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 + (1/3) * h6)
        · exact hws 0 3 1 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (2/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 + (1/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 3) (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (2/3) * h6)
  · rcases h4 with h4 | h4 | h4
    · exact hws 0 2 3 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/2) * h1 + (-1/2) * h2 + (-1/2) * h4)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 5) (by linear_combination (4/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (-4/3) * h5 + (5/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 5) (by linear_combination (2/9) * h1 + (-1/9) * h2 + (-1/9) * h3 + (1/9) * h4 + (-2/9) * h5 + (-5/9) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 5) (by linear_combination (-1/3) * h1 + (1/6) * h2 + (1/6) * h3 + (-1/6) * h4 + (1/3) * h5 + (5/6) * h6)
      · exact hws 2 4 5 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (1) * h3 + (1) * h5)
      · exact hws 2 7 3 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (1) * h3 + (-1) * h5)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 2) (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 + (1/3) * h6)
        · exact hws 0 3 2 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 5) (by linear_combination (-2/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 + (2/3) * h6)
      · exact hws 1 4 2 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (1) * h3 + (-1) * h4 + (1) * h5)
      · exact hws 2 7 3 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (1) * h3 + (-1) * h5)
  · rcases h4 with h4 | h4 | h4
    · exact hws 0 2 3 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/2) * h1 + (-1/2) * h2 + (-1/2) * h4)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 3) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 + (2/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 3) (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 + (1/3) * h6)
        · exact hg.ne (by decide : (3 : Fin 8) ≠ 4) (by linear_combination (-4/3) * h1 + (2/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (1/3) * h5 + (4/3) * h6)
      · exact hws 1 4 2 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/2) * h2 + (-1/2) * h3 + (1/2) * h4 + (-1/2) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 3 1 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 4) (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 + (1/3) * h6)
        · exact hg.ne (by decide : (3 : Fin 8) ≠ 4) (by linear_combination (-2/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (2/3) * h6)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (3 : Fin 8) ≠ 4) (by linear_combination (-2/3) * h1 + (4/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (5/3) * h5 + (-4/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 3) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 4) (by linear_combination (-2/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 + (2/3) * h6)
      · exact hws 0 3 2 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/2) * h1 + (-1/2) * h3 + (-1/2) * h4 + (1/2) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (3 : Fin 8) ≠ 4) (by linear_combination (-1/9) * h1 + (2/9) * h2 + (-1/9) * h3 + (1/9) * h4 + (-5/9) * h5 + (-2/9) * h6)
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 3) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 + (-2/3) * h6)
        · exact hws 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-2/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (2/3) * h6)

private lemma q8case20 (g : Fin 8 → ℝ) (hg : Function.Injective g) (hws : Weak8 g)
    (h1 : 2 * g 1 = g 6 + g 0)
    (h2 : 2 * g 6 = g 2 + g 3)
    (h3 : 2 * g 6 = g 4 + g 5 ∨ 2 * g 4 = g 6 + g 5 ∨ 2 * g 5 = g 6 + g 4)
    (h4 : 2 * g 7 = g 1 + g 2 ∨ 2 * g 1 = g 7 + g 2 ∨ 2 * g 2 = g 7 + g 1)
    (h5 : 2 * g 7 = g 3 + g 4 ∨ 2 * g 3 = g 7 + g 4 ∨ 2 * g 4 = g 7 + g 3)
    (h6 : 2 * g 7 = g 5 + g 0 ∨ 2 * g 5 = g 7 + g 0 ∨ 2 * g 0 = g 7 + g 5) : False := by
  rcases h3 with h3 | h3 | h3
  · exact hws 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (1) * h3)
  · rcases h4 with h4 | h4 | h4
    · rcases h5 with h5 | h5 | h5
      · exact hws 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h4 + (1) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 3) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 + (1/3) * h6)
        · exact hws 0 2 1 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 4) (by linear_combination (1/9) * h1 + (-2/9) * h2 + (-5/9) * h3 + (2/9) * h4 + (-1/9) * h5 + (5/9) * h6)
      · exact hws 1 6 5 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1) * h2 + (1) * h3 + (-1) * h4 + (-1) * h5)
    · exact hws 0 3 6 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (-1) * h2 + (1) * h4)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 3) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 5) (by linear_combination (5/9) * h1 + (2/9) * h2 + (-1/9) * h3 + (1/9) * h4 + (-2/9) * h5 + (-5/9) * h6)
        · exact hws 0 2 1 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 + (1/3) * h6)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (6 : Fin 8) ≠ 7) (by linear_combination (1/6) * h1 + (2/3) * h2 + (1/6) * h3 + (1/3) * h4 + (1/3) * h5 + (-1/6) * h6)
        · exact hws 0 7 1 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hws 0 1 4 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (2/3) * h6)
      · exact hws 0 5 1 2 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (-1) * h2 + (-1) * h3 + (-1) * h4 + (1) * h5)
  · rcases h4 with h4 | h4 | h4
    · rcases h5 with h5 | h5 | h5
      · exact hws 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h4 + (1) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 3 1 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 + (-2/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 4) (by linear_combination (-1/6) * h1 + (1/3) * h2 + (5/6) * h3 + (-1/3) * h4 + (1/6) * h5 + (-5/6) * h6)
        · exact hws 0 1 3 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (2/3) * h6)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 2) (by linear_combination (8/9) * h1 + (2/9) * h2 + (-4/9) * h3 + (7/9) * h4 + (-2/9) * h5 + (-8/9) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 4) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hws 0 1 4 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (2/3) * h6)
    · exact hws 0 3 6 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (-1) * h2 + (1) * h4)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 2) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 + (-2/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 2) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hws 0 1 2 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (2/3) * h6)
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 3 2 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 + (-2/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 4) (by linear_combination (2/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 + (-2/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 1) (by linear_combination (-5/9) * h1 + (-2/9) * h2 + (1/9) * h3 + (-1/9) * h4 + (-1/9) * h5 + (2/9) * h6)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 2) (by linear_combination (4/15) * h1 + (1/15) * h2 + (-2/15) * h3 + (-7/15) * h4 + (-1/15) * h5 + (-4/15) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 3) (by linear_combination (2/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 + (-2/3) * h6)
        · exact hws 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (2/3) * h6)

private lemma q8case21 (g : Fin 8 → ℝ) (hg : Function.Injective g) (hws : Weak8 g)
    (h1 : 2 * g 1 = g 6 + g 0)
    (h2 : 2 * g 2 = g 6 + g 3)
    (h3 : 2 * g 6 = g 4 + g 5 ∨ 2 * g 4 = g 6 + g 5 ∨ 2 * g 5 = g 6 + g 4)
    (h4 : 2 * g 7 = g 1 + g 2 ∨ 2 * g 1 = g 7 + g 2 ∨ 2 * g 2 = g 7 + g 1)
    (h5 : 2 * g 7 = g 3 + g 4 ∨ 2 * g 3 = g 7 + g 4 ∨ 2 * g 4 = g 7 + g 3)
    (h6 : 2 * g 7 = g 5 + g 0 ∨ 2 * g 5 = g 7 + g 0 ∨ 2 * g 0 = g 7 + g 5) : False := by
  rcases h3 with h3 | h3 | h3
  · rcases h4 with h4 | h4 | h4
    · rcases h5 with h5 | h5 | h5
      · exact hws 0 5 1 2 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (-1) * h2 + (-1) * h3 + (-1) * h4 + (1) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (3 : Fin 8) ≠ 4) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 + (-1/3) * h6)
        · exact hws 0 3 5 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 + (-2/3) * h6)
        · exact hg.ne (by decide : (6 : Fin 8) ≠ 7) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (1/6) * h3 + (-2/3) * h4 + (-1/6) * h5 + (-1/6) * h6)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (3 : Fin 8) ≠ 4) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 + (1/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 5) (by linear_combination (5/12) * h1 + (-1/12) * h2 + (1/6) * h3 + (-1/6) * h4 + (1/12) * h5 + (-5/12) * h6)
        · exact hws 0 3 4 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 + (1/3) * h6)
    · exact hws 0 2 3 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h2 + (1) * h4)
    · exact hws 0 7 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h2 + (-1) * h4)
  · rcases h4 with h4 | h4 | h4
    · rcases h5 with h5 | h5 | h5
      · exact hws 0 6 3 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (-1) * h2 + (1) * h3 + (-2) * h4 + (2) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 3) (by linear_combination (-1/6) * h1 + (1/3) * h2 + (-1/6) * h3 + (-1/3) * h4 + (-1/3) * h5 + (1/6) * h6)
        · exact hg.ne (by decide : (3 : Fin 8) ≠ 4) (by linear_combination (1/9) * h1 + (1/9) * h2 + (-2/9) * h3 + (2/9) * h4 + (5/9) * h5 + (-1/9) * h6)
        · exact hws 0 2 1 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 + (1/3) * h6)
      · exact hws 3 7 5 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1) * h3 + (-1) * h5)
    · exact hws 0 2 3 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h2 + (1) * h4)
    · exact hws 0 7 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h2 + (-1) * h4)
  · rcases h4 with h4 | h4 | h4
    · rcases h5 with h5 | h5 | h5
      · exact hws 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h4 + (1) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (3 : Fin 8) ≠ 5) (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (2/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 3) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (-2/3) * h5 + (-2/3) * h6)
        · exact hws 0 1 2 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (2/3) * h6)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 5) (by linear_combination (2/3) * h1 + (2/3) * h2 + (-4/3) * h3 + (4/3) * h4 + (-2/3) * h5 + (-5/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 5) (by linear_combination (-1/6) * h1 + (-1/6) * h2 + (1/3) * h3 + (-1/3) * h4 + (1/6) * h5 + (-5/6) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 5) (by linear_combination (1/9) * h1 + (1/9) * h2 + (-2/9) * h3 + (2/9) * h4 + (-1/9) * h5 + (5/9) * h6)
    · exact hws 0 2 3 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h2 + (1) * h4)
    · exact hws 0 7 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h2 + (-1) * h4)

private lemma q8case22 (g : Fin 8 → ℝ) (hg : Function.Injective g) (hws : Weak8 g)
    (h1 : 2 * g 1 = g 6 + g 0)
    (h2 : 2 * g 3 = g 6 + g 2)
    (h3 : 2 * g 6 = g 4 + g 5 ∨ 2 * g 4 = g 6 + g 5 ∨ 2 * g 5 = g 6 + g 4)
    (h4 : 2 * g 7 = g 1 + g 2 ∨ 2 * g 1 = g 7 + g 2 ∨ 2 * g 2 = g 7 + g 1)
    (h5 : 2 * g 7 = g 3 + g 4 ∨ 2 * g 3 = g 7 + g 4 ∨ 2 * g 4 = g 7 + g 3)
    (h6 : 2 * g 7 = g 5 + g 0 ∨ 2 * g 5 = g 7 + g 0 ∨ 2 * g 0 = g 7 + g 5) : False := by
  rcases h3 with h3 | h3 | h3
  · rcases h4 with h4 | h4 | h4
    · rcases h5 with h5 | h5 | h5
      · exact hws 0 3 1 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h2 + (-1) * h4 + (1) * h5)
      · exact hws 0 4 1 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h2 + (-1) * h4 + (-1) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 4) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 + (1/3) * h6)
        · exact hws 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 1) (by linear_combination (-7/15) * h1 + (-1/15) * h2 + (-4/15) * h3 + (1/15) * h4 + (-2/15) * h5 + (4/15) * h6)
    · exact hws 0 6 2 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h4)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 4) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 + (-1/3) * h6)
        · exact hws 0 4 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hws 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 + (1/3) * h6)
      · exact hws 0 5 1 2 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (-1) * h2 + (-1) * h3 + (-1) * h4 + (1) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 5 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 3) (by linear_combination (1/9) * h1 + (-5/9) * h2 + (-2/9) * h3 + (2/9) * h4 + (-1/9) * h5 + (-1/9) * h6)
        · exact hws 0 1 3 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (2/3) * h6)
  · rcases h4 with h4 | h4 | h4
    · rcases h5 with h5 | h5 | h5
      · exact hws 0 2 5 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h2 + (1) * h3 + (-2) * h4 + (2) * h5)
      · exact hws 0 4 1 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h2 + (-1) * h4 + (-1) * h5)
      · exact hws 2 7 3 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (1) * h3 + (-1) * h5)
    · exact hws 0 6 2 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h4)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 3) (by linear_combination (1/6) * h1 + (-1/3) * h2 + (1/6) * h3 + (1/3) * h4 + (1/3) * h5 + (-1/6) * h6)
        · exact hws 0 6 2 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 + (-2/3) * h6)
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 2) (by linear_combination (2/9) * h1 + (-1/9) * h2 + (-1/9) * h3 + (-5/9) * h4 + (-2/9) * h5 + (1/9) * h6)
      · exact hws 1 4 2 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (1) * h3 + (-1) * h4 + (1) * h5)
      · exact hws 2 7 3 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (1) * h3 + (-1) * h5)
  · rcases h4 with h4 | h4 | h4
    · rcases h5 with h5 | h5 | h5
      · exact hws 0 3 1 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h2 + (-1) * h4 + (1) * h5)
      · exact hws 0 4 1 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h2 + (-1) * h4 + (-1) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (1 : Fin 8) ≠ 4) (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 + (-2/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 1) (by linear_combination (-5/9) * h1 + (1/9) * h2 + (4/9) * h3 + (-1/9) * h4 + (2/9) * h5 + (-4/9) * h6)
        · exact hws 0 4 2 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 + (2/3) * h6)
    · exact hws 0 6 2 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h4)
    · rcases h5 with h5 | h5 | h5
      · rcases h6 with h6 | h6 | h6
        · exact hg.ne (by decide : (2 : Fin 8) ≠ 5) (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (2/3) * h5 + (-1/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 2) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (-2/3) * h5 + (-2/3) * h6)
        · exact hws 0 1 3 7 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 + (2/3) * h6)
      · exact hws 1 6 2 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (-1) * h4 + (1) * h5)
      · rcases h6 with h6 | h6 | h6
        · exact hws 0 6 2 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 + (-2/3) * h6)
        · exact hws 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 + (-2/3) * h6)
        · exact hg.ne (by decide : (0 : Fin 8) ≠ 2) (by linear_combination (-5/21) * h1 + (1/21) * h2 + (4/21) * h3 + (-10/21) * h4 + (2/21) * h5 + (8/21) * h6)

theorem apEdges_Q8Free {F : Finset ℝ} (h : Is45 (F : Set ℝ)) :
    Q8Free (apEdges F) := by
  intro g hg ⟨e1, e4, e2, e5, e3, e6⟩
  obtain ⟨h1, m6, m0, m1⟩ := ap3 e1 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h2, -, m2, m3⟩ := ap3 e2 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h3, -, m4, m5⟩ := ap3 e3 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h4, m7, -, -⟩ := ap3 e4 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h5, -, -, -⟩ := ap3 e5 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h6, -, -, -⟩ := ap3 e6 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  have hm : ∀ i, g i ∈ F := by intro i; fin_cases i <;> assumption
  have hw : Weak8 g := by
    intro a b c d hab hcd hac had hs
    rcases weakSidon h (hm a) (hm b) (hm c) (hm d) (hg.ne hab) (hg.ne hcd) hs with
      ⟨e, -⟩ | ⟨e, -⟩
    · exact hac (hg e)
    · exact had (hg e)
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · exact q8case00 g hg hw h1 h2 h3 h4 h5 h6
  · exact q8case01 g hg hw h1 h2 h3 h4 h5 h6
  · exact q8case02 g hg hw h1 h2 h3 h4 h5 h6
  · exact q8case10 g hg hw h1 h2 h3 h4 h5 h6
  · exact q8case11 g hg hw h1 h2 h3 h4 h5 h6
  · exact q8case12 g hg hw h1 h2 h3 h4 h5 h6
  · exact q8case20 g hg hw h1 h2 h3 h4 h5 h6
  · exact q8case21 g hg hw h1 h2 h3 h4 h5 h6
  · exact q8case22 g hg hw h1 h2 h3 h4 h5 h6

end Liu757

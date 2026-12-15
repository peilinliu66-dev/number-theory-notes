-- Copy to lean/VerifyAfter.lean only after proving JSP269.erdos_323 in JSP269.Solution.
import JSP269.Solution
open Filter Asymptotics
noncomputable section

/-- Adapted from Formal Conjectures, problem 323.
Copyright 2026 The Formal Conjectures Authors. Apache License 2.0. -/
def targetCount (k m x : ℕ) : ℕ :=
  { n : ℕ | n ≤ x ∧ ∃ (v : Fin m → ℕ), n = ∑ i, v i ^ k }.ncard

example : JSP269.f = targetCount := rfl

theorem original323 :
    (∀ k ≥ 1, ∀ ε > (0 : ℝ),
      (fun (x : ℕ) ↦ (x : ℝ) ^ (1 - ε)) =O[atTop]
        (fun (x : ℕ) ↦ (targetCount k k x : ℝ))) ∧
    (∀ k m : ℕ, 1 ≤ m → m < k →
      (fun (x : ℕ) ↦ (x : ℝ) ^ ((m : ℝ) / (k : ℝ))) =O[atTop]
        (fun (x : ℕ) ↦ (targetCount k m x : ℝ))) :=
  JSP269.erdos_323

#print axioms original323
#print axioms JSP269.erdos_323

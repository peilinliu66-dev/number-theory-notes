/-
The finite selection lemma needed for the arithmetic Jacobian proof.
This definition is only a statement; no instance of it is assumed.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
open Filter
namespace JSP269

def SieveSpec : Prop :=
  ∀ (m k : ℕ), 2 ≤ m → m ≤ k → ∀ η : ℝ, 0 ≤ η → (m = k → 0 < η) →
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ P : ℕ in atTop,
  ∃ (B : Fin m → ℕ) (S : Finset (Fin m → ℕ)),
    (∀ i, 0 < B i ∧ B i ≤ P) ∧
    ((P : ℝ) ^ ((m : ℝ) - η) ≤ C * (S.card : ℝ)) ∧
    ∀ x ∈ S, (∀ i, 0 < x i ∧ x i ≤ B i) ∧
    ∀ v : Fin m → ℤ, (∑ i, (x i : ℤ) ^ (k - 1) * v i) = 0 →
      (∀ i, |(v i : ℝ)| ≤ (B i : ℝ) * (P : ℝ) ^ δ) → v = 0

end JSP269

import OPL.Liu757.Final

/- A separate client restating the real problem, with all quantifiers exposed.
   This file depends on the proof library, not the other way round.
   Definitions adapted from the Formal Conjectures Authors (Apache-2.0);
   see OPL/Erdos757/Statement.lean and README.md. -/

open scoped Pointwise

namespace Check757

def admits (c : ℝ) : Prop :=
  ∀ A : Set ℝ, A.Finite →
  (∀ B ⊆ A, B.ncard = 4 → 11 ≤ (B - B).ncard) →
  ∃ S ⊆ A,
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a + c = b + d → (a = b ∧ c = d) ∨ (a = d ∧ c = b)) ∧
      c * A.ncard ≤ (S.ncard : ℝ)

theorem agreement (c : ℝ) : admits c ↔ Erdos757.IsAdmissible c := Iff.rfl

theorem lower : admits (5 / 9) := @Liu757.five_ninths

theorem exact_value : sSup {c : ℝ | admits c} = (5 : ℝ) / 9 :=
  Liu757.erdos_757

end Check757

#print axioms Check757.agreement
#print axioms Check757.lower
#print axioms Check757.exact_value


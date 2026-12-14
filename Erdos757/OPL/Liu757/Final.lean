module

public import OPL.Liu757.LastHarbor
public import OPL.Liu757.Bridge

@[expose] public section

/-!
# Erdős Problem #757: the optimal constant is 5/9

Mathematical lower bound: Peilin Liu, *JSP-000621*, Proposition 4, and
the transversal budget in the supplementary Theorem 1. The proof below
uses the F₇ centre exception in the test for unmarking a row and the
combinatorial rank (a minimum over actual families) in the last merger.
Upper bound and transfer to the original real Sidon problem:
Open Problems Lab / Christopher Gilson. See README and LICENSE.
-/

namespace Liu757
open OpenProblemsLab.HY
open OpenProblemsLab.E757.ConjA

variable {α : Type*} [DecidableEq α] [Infinite α]

/-- A smallest failing piece would produce an impossible common rail. -/
theorem noFirstFailure (O E : Family α) (hc : Challenge O E) (hn : ¬ Good O E) : False := by
  obtain ⟨e,x,y,z,f,g,h⟩ := (hc.failure hn).braces
  obtain ⟨T,hd⟩ := h.dart
  obtain ⟨A,B,hm⟩ := hd.glow.marina (fun _ hi hs => hd.proper_f hi hs)
  obtain ⟨d⟩ := hm.quay
  exact d.impossible

/-- Proposition 4 on any infinite ambient type (all families are finite). -/
theorem propositionFour : PropFour α :=
  propFour_of_no_challenge noFirstFailure

/-- The inequality used in the application, with the actual support size. -/
theorem transversal_bound {E : Family α} (hQ : InQ E) :
    9 * τ E ≤ 3 * (verts E).card + E.card :=
  priced_of_pieceGoal (pieceGoal_of_bareGoal propositionFour.bare) hQ

/-- The progression-set version, not a hypothesis on the final result. -/
theorem conjectureASet : ConjectureASet :=
  conjectureASet_of_bareGoal propositionFour.bare

/-- The sharp fraction is attained on every admissible finite input. -/
theorem five_ninths : Erdos757.IsAdmissible ((5 : ℝ) / 9) :=
  isAdmissible_five_ninths_of_conjectureASet conjectureASet

/-- Erdős #757, with no assumptions. -/
theorem erdos_757 :
    sSup {c : ℝ | Erdos757.IsAdmissible c} = (5 : ℝ) / 9 :=
  sSup_eq_five_ninths_of_conjectureASet conjectureASet

end Liu757

#print axioms Liu757.propositionFour
#print axioms Liu757.transversal_bound
#print axioms Liu757.conjectureASet
#print axioms Liu757.five_ninths
#print axioms Liu757.erdos_757

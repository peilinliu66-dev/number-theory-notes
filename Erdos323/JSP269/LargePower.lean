/-
Unconditional assembly of the arithmetic Jacobian ingredient, by the
arithmetic half of OpenAI's Vojta project (RationalReduction.lean).
No use is made here of Lang uniformity or a theorem about varying fibres.
-/
import JSP269.LargeGiven
import OAI.NumberTheory.Vojta.Geometry.Boundary.TruncatedCosts
import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Jacobian
import OAI.NumberTheory.Vojta.Geometry.Slope.TangentTensorBound
import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCertificate
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.BoundedDegree
import OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerBound

noncomputable section
open Filter Real Asymptotics
open OAI.NumberTheory.Vojta.Geometry
namespace JSP269.Scale

theorem jacobian : ArithmeticJacobian.BoundedDegreeJacobianBound :=
  have rational : Boundary.RationalLogJacobianBound :=
    Boundary.rational Jacobian.integerJacobianBound
  have tensor : TensorBound := tensorBound InvariantTheory.tensorPrinciple dlogIsometry
  ArithmeticJacobian.boundedDegreeJacobianBound dlogIsometry (arithLimitTheorem rational) tensor

theorem subcritical_eventually (m : ℕ) (hm : 1 ≤ m) :
    ∃ K : ℕ, ∀ k ≥ K,
      (fun x : ℕ => (x:ℝ)^((m:ℝ)/(k:ℝ))) =O[atTop] (fun x : ℕ => (f k m x : ℝ)) :=
  large_given_jacobian jacobian m hm

#print axioms JSP269.Scale.subcritical_eventually
end JSP269.Scale

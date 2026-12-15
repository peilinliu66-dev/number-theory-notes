/-
An arithmetic chart can measure any one coordinate by Cramer's rule.
The two-place comparison uses the actual selected column in K, not
formal differentiation after specialization to a number field.
-/
import JSP269.Tiny
import Mathlib.LinearAlgebra.Determinant

noncomputable section
open Filter Real Module
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open scoped Classical
namespace JSP269.Scale
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {K : Type} [Field K] [CharZero K]

def evalK (φ : K →+* U u) (x : K) : ℕ → ℚ := (φ x).rep

lemma isEvalK (φ : K →+* U u) : IsEval (F := fun _ => ℚ) u (evalK φ) := by
  constructor
  · exact (Ultrafield.mk_eq_zero (u := u) (x := (φ 0).rep)).mp (by simp)
  · exact (Ultrafield.mk_eq_mk (u := u) (x := (φ 1).rep) (y := 1)).mp (by simp)
  · intro x y
    exact (Ultrafield.mk_eq_mk (u := u) (x := (φ (x+y)).rep)
      (y := (φ x).rep + (φ y).rep)).mp (by simp)
  · intro x y
    exact (Ultrafield.mk_eq_mk (u := u) (x := (φ (x*y)).rep)
      (y := (φ x).rep * (φ y).rep)).mp (by simp)

variable {I : Type} [Fintype I] [DecidableEq I]
lemma coord_det (b : Basis I K Ω[K⁄ℚ]) (i : I) (x : Ω[K⁄ℚ]) :
    b.det (Function.update (⇑b) i x) = b.coord i x := by
  suffices b.det.toMultilinearMap.toLinearMap b i = b.coord i by
    exact DFunLike.congr_fun this x
  apply b.ext
  intro j
  rcases eq_or_ne j i with (rfl | h)
  · simp [MultilinearMap.toLinearMap_apply,Basis.coord_apply,b.det_self]
  · rw [MultilinearMap.toLinearMap_apply, Basis.coord_apply, b.repr_self,
      Finsupp.single_apply, if_neg h]
    exact b.det.map_eq_zero_of_eq _ (by simp [h]) h

variable [Algebra.EssFiniteType ℚ K]

theorem small_ratio (jac : BoundedDegreeJacobianBound) (φ : K →+* U u)
    (hH : Tendsto H u atTop)
    (hht : ∀ x : K, ∃ C, ∀ᶠ i in u, height (evalK φ x i) ≤ C * H i)
    (b : Basis I K Ω[K⁄ℚ]) (f : Bool → I → K)
    (hf : ∀ a j, f a j ≠ 0) (hc : ∀ a j, Cheap H (φ (f a j)))
    (J : Bool → K) (hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j)))
    (hJ0 : ∀ a, J a ≠ 0) : Tiny H (φ (J true / J false)) := by
  rw [map_div₀, ← Ultrafield.mk_rep (φ (J true)), ← Ultrafield.mk_rep (φ (J false)),
    ← Ultrafield.mk_div, tiny_mk]
  intro ε he
  have he' : 0 < ε/2 := by positivity
  have hdeg : ∃ r, ∀ _i : ℕ, Module.finrank ℚ ℚ ≤ r := ⟨_,fun _ => le_rfl⟩
  have hbound := jac (isEvalK φ) hdeg hH hht b f hf J hJ hJ0 he'
  have hcover := Cheap.joint (z := fun w : Bool × I => φ (f w.1 w.2))
    (fun w => hc w.1 w.2) he' hH
  filter_upwards [hbound,hcover] with i hi hi'
  obtain ⟨M,hM,hm,hh⟩ := hi'
  let j := fun a => evalK φ (J a) i
  let y := fun a l => evalK φ (f a l) i
  have h := (paid_pair j y hM (fun a l => hh (a,l))).trans (hi (winner j))
  simp [Rat.numberField_discr] at h
  change height (j true / j false) ≤ _
  linarith

theorem small_dlog_coord (jac : BoundedDegreeJacobianBound) (φ : K →+* U u)
    (hH : Tendsto H u atTop)
    (hht : ∀ x : K, ∃ C, ∀ᶠ i in u, height (evalK φ x i) ≤ C * H i)
    (b : Basis I K Ω[K⁄ℚ]) (g : I → K)
    (hb : ∀ i, b i = dlog ℚ (g i))
    (hg : ∀ i, g i ≠ 0) (hgc : ∀ i, Cheap H (φ (g i))) (i : I)
    (z : K) (hz : z ≠ 0) (hc : Cheap H (φ z)) :
    Tiny H (φ (b.coord i (dlog ℚ z))) := by
  let q := b.coord i (dlog ℚ z)
  change Tiny H (φ q)
  by_cases hq : q = 0
  · rw [hq,map_zero]
    simpa using Tiny.sub hH (tiny_one (u := u) hH) (tiny_one hH)
  let f : Bool → I → K := fun a => if a then Function.update g i z else g
  let J : Bool → K := fun a => if a then q else 1
  have hf : ∀ a j, f a j ≠ 0 := by
    intro a j; cases a <;> by_cases hj : j = i <;> simp [f,hj,hg,hz]
  have hfc : ∀ a j, Cheap H (φ (f a j)) := by
    intro a j; cases a <;> by_cases hj : j = i <;> simp [f,hj,hgc,hc]
  have hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j)) := by
    intro a; cases a
    · simpa [J,f,← hb] using b.det_self.symm
    · change q = b.det _
      rw [show q = _ from (coord_det b i (dlog ℚ z)).symm]
      congr 1
      funext j
      by_cases hj : j = i <;> simp [f,hj,hb]
  have hJ0 : ∀ a, J a ≠ 0 := by intro a; cases a <;> simp [J,hq]
  simpa [J] using small_ratio jac φ hH hht b f hf hfc J hJ hJ0

end JSP269.Scale

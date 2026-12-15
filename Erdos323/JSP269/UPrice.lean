/-
Uniform upper price for the switched logarithmic charts in the
vertical row basis. The chart set is finite before specialization.
-/
import JSP269.UChart

noncomputable section
open Module Matrix Finset Real Filter KaehlerDifferential
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open JSP269.Scale
open scoped Classical

namespace JSP269.Vertical
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
variable {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]

theorem chart_upper (jac : BoundedDegreeJacobianBound) (φ : K →+* U u)
    (hH : Tendsto H u atTop)
    (hht : ∀ x : K, ∃ C, ∀ᶠ n in u, height (evalK φ x n) ≤ C * H n)
    (b : Basis I K Ω[K⁄ℚ]) (g : J → K) (hg : ∀ j, g j ≠ 0)
    (x : ℕ → J → ℕ) (h : ∀ j, (Ultrafield.mk (fun n => (x n j : ℚ)) : U u) = φ (g j))
    (e₀ : I → J) (hb : ∀ i, b i = D ℚ K (g (e₀ i))) :
    ∀ᶠ n in u, minor (evRows φ (fieldRows b g) n) e₀ ≠ 0 ∧
      ∀ sel : Place ℚ → I → J, (∀ v, minor (evRows φ (fieldRows b g) n) (sel v) ≠ 0) →
        (∑ᶠ v : Place ℚ, v.weight * chart (evRows φ (fieldRows b g) n) (x n) (sel v) v)
         ≤ H n := by
  let M := fieldRows b g
  let A := {e : I → J // minor M e ≠ 0}
  have he₀ : minor M e₀ ≠ 0 := by
    have ht : minor M e₀ = b.det b := by
      change b.det (fun i => D ℚ K (g (e₀ i))) = _
      simp [←hb]
    rw [ht,b.det_self]; exact one_ne_zero
  let : Nonempty A := ⟨e₀,he₀⟩
  let f : A → I → K := fun a i => g (a.val i)
  let Jb : A → K := fun a => b.det (fun i => dlog ℚ (f a i))
  have hf : ∀ a i, f a i ≠ 0 := fun _ _ => hg _
  have hJ : ∀ a, Jb a ≠ 0 := by
    intro a ha
    have he := field_minor b g a.val
    exact a.property (he.trans ((congrArg ((∏ i, g (a.val i)) * ·) ha).trans (mul_zero _)))
  have hdeg : ∃ r, ∀ _i : ℕ, Module.finrank ℚ ℚ ≤ r := ⟨_,fun _ => le_rfl⟩
  have hbound := jac (isEvalK φ) hdeg hH hht b f hf Jb (fun _ => rfl) hJ
    (show (0:ℝ) < 1 by norm_num)
  have hF (j : J) : ∀ᶠ n in u, (x n j : ℚ) = evalK φ (g j) n :=
    Ultrafield.mk_eq_iff.mp (h j)
  filter_upwards [hbound,eventually_all.mpr (ev_chart φ b g hg x h),eventually_all.mpr hF]
    with n hn he hx
  refine ⟨(he e₀).1.mpr he₀,fun sel hsel => ?_⟩
  let t : Place ℚ → A := fun v => ⟨sel v,(he _).1.mp (hsel v)⟩
  have hh := hn t
  simp only [Rat.numberField_discr,Int.cast_one,abs_one,log_one,zero_div,
    one_mul,zero_add] at hh
  apply le_trans _ hh
  refine le_of_eq (congrArg (fun z : Place ℚ → ℝ => ∑ᶠ v, z v) (funext fun v => ?_))
  change v.weight * chart _ _ _ _ = _
  unfold chart
  rw [(he (sel v)).2, show (fun i => (x n (sel v i) : ℚ)) =
    (fun i => evalK φ (f (t v) i) n) from funext fun i => hx _]

end JSP269.Vertical

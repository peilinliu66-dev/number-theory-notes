/-
A uniform bound on the absolute differential rank of any finite family
on a common level having the selected lattice property. The common value
is included only once, regardless of the size of the family.
-/
import JSP269.Levels
import JSP269.UPrice

noncomputable section
open Module Matrix Finset Real Filter KaehlerDifferential
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open JSP269.Scale
open scoped Classical

namespace JSP269.Vertical
variable {u : Ultrafilter ℕ} {P : ℕ → ℕ} {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
variable {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K] {m k : ℕ}

theorem rank_limit (jac : BoundedDegreeJacobianBound) (φ : K →+* U u)
    (hp : Tendsto P u atTop) (hk : 0 < k)
    {θ δ : ℝ} (hθ : 0 < θ) (hδ : θ + θ ≤ δ) (hθ' : θ + θ < 1)
    (hht : ∀ a : K, ∃ C, ∀ᶠ n in u, height (evalK φ a n) ≤ C * log (P n))
    (b : Basis I K Ω[K⁄ℚ]) (g : Slots T m → K) (hg : ∀ j, g j ≠ 0)
    (x : ℕ → Slots T m → ℕ) (B : ℕ → Fin m → ℕ)
    (hx : ∀ j, (Ultrafield.mk (fun n => (x n j : ℚ)) : U u) = φ (g j))
    (hy : ∀ t, ∑ j, g (some (t,j)) ^ k = g none)
    (hl : ∀ n, Layer k (P n) δ (B n) (x n))
    (e₀ : I → Slots T m) (hb : ∀ i, b i = D ℚ K (g (e₀ i))) :
    (Fintype.card I : ℝ) * θ ≤ (k : ℝ) + 3 := by
  have htop : Tendsto (fun n => (P n : ℝ)) u atTop := tendsto_natCast_atTop_atTop.comp hp
  have hh : Tendsto (fun n => log (P n : ℝ)) u atTop := tendsto_log_atTop.comp htop
  have he := (tendsto_rpow_atTop hθ).comp htop
  have hupper := chart_upper jac φ hh hht b g hg x hx e₀ hb
  let A := evRows φ (fieldRows b g)
  have ht : ∀ᶠ n in u, ∀ i, tangent k (x n) (A n i) :=
    eventually_all.mpr fun i => eventually_all.mpr fun t => ev_kernel φ b g x hx hy i t
  obtain ⟨n, ⟨hn, hn'⟩, htt, hn'', hr⟩ :=
    (hupper.and (ht.and ((hp.eventually (eventually_gt_atTop 1)).and
      (he.eventually (eventually_ge_atTop (Fintype.card I : ℝ)))))).exists
  have hP : (1:ℝ) < P n := by exact_mod_cast hn''
  have hP' : 0 < (P n:ℝ) := zero_lt_one.trans hP
  let C := (P n : ℝ) ^ θ
  have hc : 0 < C := Real.rpow_pos_of_pos hP' _
  have hd : (Fintype.card I:ℝ) * C ≤ (P n:ℝ) ^ (θ+θ) := by
    rw [Real.rpow_add hP']; exact mul_le_mul_of_nonneg_right hr hc.le
  have hd₁ := hd.trans (Real.rpow_le_rpow_of_exponent_le hP.le hδ)
  have hd₂ : (Fintype.card I:ℝ) * C < P n :=
    hd.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt hP hθ').trans_eq (Real.rpow_one _))
  have hl' := hl n
  obtain ⟨sel,hgood,hineq⟩ := weighted_price (A n) e₀ hn (layer_pos hl')
    (widths (P n) (B n)) (widths_pos hn'' hl'.2.1)
    ((P n : ℝ) ^ (k+2)) (by positivity) (layer_bill hn'' hl' (A n)) C hc
    (fun z h₁ h₂ => safe_kernel hn'' hk hl' z (tangent_combination _ _ htt z h₁) hd₁ hd₂ h₂)
  have h : log (C ^ Fintype.card I) - log ((P n:ℝ) ^ (k+2)) ≤ log (P n:ℝ) :=
    hineq.trans (hn' sel hgood)
  unfold C at h
  rw [log_pow,log_pow,log_rpow hP'] at h
  push_cast at h
  apply le_of_mul_le_mul_right _ (log_pos hP)
  linarith

end JSP269.Vertical

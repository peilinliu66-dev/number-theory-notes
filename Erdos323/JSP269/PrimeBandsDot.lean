/- The prime-band density input for the finite short-kernel sieve. -/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Finset Real
open scoped Asymptotics
noncomputable section
namespace JSP269.PrimeBandsDot

lemma theta_half_eventually :
    ∀ᶠ x : ℝ in atTop, (log 2 / 2) * x ≤ Chebyshev.theta x := by
  have hε : 0 < log 2 / 16 := by positivity
  have hsm := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound hε
  filter_upwards [hsm, eventually_ge_atTop (4 : ℝ)] with x hs hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hl : 0 ≤ log x := log_nonneg hx1
  have hroot : 1 ≤ √x := Real.one_le_sqrt.mpr hx1
  have hroot_sq : (√x)^2 = x := Real.sq_sqrt hx0
  change ‖log x‖ ≤ (log 2 / 16) * ‖x ^ ((1 : ℝ) / 2)‖ at hs
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg x),
    Real.norm_of_nonneg hl] at hs
  have hxp : x + 2 ≤ x^2 := by nlinarith
  have hlog2 : log (x + 2) ≤ 2 * log x := by
    calc
      log (x + 2) ≤ log (x^2) := Real.log_le_log (by positivity) hxp
      _ = 2 * log x := by rw [Real.log_pow]; norm_num
  have h4 : log (x + 2) + 2 * √x * log x ≤ 4 * √x * log x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hroot) hl]
  have hprod := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * √x by positivity)
  have htheta := Chebyshev.theta_ge' hx1
  have hmain := mul_nonneg (show 0 ≤ x / 4 - 1 by linarith) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  nlinarith [hprod, h4, htheta, hmain, hroot_sq]

def harmonicPrimes (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n, (p : ℝ)⁻¹

lemma harmonic_shell (n : ℕ) (hn : 2 ≤ n)
    (hθ : (log 2 / 2) * ((16*n : ℕ) : ℝ) ≤ Chebyshev.theta (16*n : ℕ)) :
    log 2 / (4 * log ((16*n : ℕ) : ℝ)) ≤
      harmonicPrimes (16*n) - harmonicPrimes n := by
  let b : ℕ := 16*n
  have hnb : n ≤ b := by dsimp [b]; omega
  have hb : (1 : ℝ) < b := by
    exact_mod_cast (show 1 < b from (by omega : 1 < n).trans_le hnb)
  have hLb : 0 < log (b : ℝ) := log_pos hb
  have hs : Nat.primesLE n ⊆ Nat.primesLE b := Nat.primesLE_mono hnb
  let s := Nat.primesLE b \ Nat.primesLE n
  have hS : ∑ p ∈ s, log (p : ℝ) =
      Chebyshev.theta b - Chebyshev.theta n := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
    exact Finset.sum_sdiff_eq_sub hs
  have hH : ∑ p ∈ s, (p : ℝ)⁻¹ = harmonicPrimes b - harmonicPrimes n := by
    unfold harmonicPrimes
    exact Finset.sum_sdiff_eq_sub hs
  have hm : ∑ p ∈ s, log (p : ℝ) ≤
      ((b : ℝ) * log (b : ℝ)) * ∑ p ∈ s, (p : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp' := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp'.2.pos
    have hpb : (p : ℝ) ≤ b := by exact_mod_cast hp'.1
    have hlog := Real.log_le_log hp0 hpb
    calc
      log (p : ℝ) ≤ log (b : ℝ) := hlog
      _ ≤ ((b : ℝ) * log (b : ℝ)) * (p : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hp0]
        nlinarith [mul_le_mul_of_nonneg_right hpb hLb.le]
  rw [hS, hH] at hm
  have hl4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
  have hu := Chebyshev.theta_le_log4_mul_x (show 0 ≤ (n : ℝ) by positivity)
  rw [hl4] at hu
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb0 : 0 < (b : ℝ) := zero_lt_one.trans hb
  have hbEq : (b : ℝ) = 16 * (n : ℝ) := by simp [b]
  have hl₂ : 0 < log (2 : ℝ) := by positivity
  change log 2 / (4 * log (b : ℝ)) ≤ harmonicPrimes b - harmonicPrimes n
  rw [div_le_iff₀ (by positivity)]
  have hlow : (log 2 / 2) * (b : ℝ) ≤ Chebyshev.theta b := hθ
  have hnL : 0 ≤ (n : ℝ) * log 2 :=
    mul_nonneg hn0.le hl₂.le
  have hpaid : (b : ℝ) * log 2 ≤
      4 * (Chebyshev.theta b - Chebyshev.theta n) := by
    rw [hbEq] at hlow ⊢
    nlinarith [hlow, hu, hnL]
  have hstep := hpaid.trans
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 4))
  apply (le_of_mul_le_mul_left · hb0)
  convert hstep using 1
  ring

#print axioms theta_half_eventually
#print axioms harmonic_shell

lemma harmonic_pow_step_eventually :
    ∀ᶠ j : ℕ in atTop, 1 / (16 * ((j+1 : ℕ) : ℝ)) ≤
      harmonicPrimes (16^(j+1)) - harmonicPrimes (16^j) := by
  have ht : Tendsto (fun j : ℕ => (16:ℝ)^(j+1)) atTop atTop := by
    rw [show (fun j : ℕ => (16:ℝ)^(j+1)) = (fun j : ℕ => (16:ℝ)^j) ∘ (fun j : ℕ => j+1) by rfl]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (16:ℝ))).comp
      (tendsto_add_atTop_nat 1)
  filter_upwards [theta_half_eventually.filter_mono ht, eventually_ge_atTop (1:ℕ)] with j hj hj1
  have hn : 2 ≤ (16:ℕ)^j := by
    calc
      2 ≤ (16:ℕ)^1 := by norm_num
      _ ≤ (16:ℕ)^j := Nat.pow_le_pow_right (by norm_num) hj1
  have hj' : (log 2 / 2) * ((16*(16^j) : ℕ) : ℝ) ≤
      Chebyshev.theta (16*(16^j) : ℕ) := by
    have he : ((16*(16^j) : ℕ) : ℝ) = (16:ℝ)^(j+1) := by
      push_cast
      rw [pow_succ, mul_comm]
    rw [he]
    exact hj
  have hs := harmonic_shell _ hn hj'
  have heq : 16*(16^j) = (16:ℕ)^(j+1) := by rw [pow_succ, mul_comm]
  rw [heq] at hs
  have hlog : log (16:ℝ) = 4 * log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
    norm_num
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, hlog] at hs
  have hlog2 : log (2:ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  convert hs using 1
  field_simp
  ring

lemma harmonic_pow_block {a b : ℕ} (hab : a ≤ b) (_hb : 0 < b)
    (hs : ∀ j ≥ a, 1 / (16 * ((j+1:ℕ):ℝ)) ≤
      harmonicPrimes (16^(j+1)) - harmonicPrimes (16^j)) :
    ((b-a:ℕ):ℝ) / (16 * (b:ℝ)) ≤
      harmonicPrimes (16^b) - harmonicPrimes (16^a) := by
  let c : ℝ := 1 / (16 * (b:ℝ))
  have hc (j : ℕ) (hj : a ≤ j) (hjb : j+1 ≤ b) :
      c ≤ harmonicPrimes (16^(j+1)) - harmonicPrimes (16^j) := by
    have h0 : (0:ℝ) < 16 * ((j+1:ℕ):ℝ) := by positivity
    have hle : (16:ℝ) * ((j+1:ℕ):ℝ) ≤ 16 * (b:ℝ) := by
      gcongr
    exact (one_div_le_one_div_of_le h0 hle).trans (hs j hj)
  have grow (t : ℕ) (ht : t ≤ b-a) :
      c * (t:ℝ) ≤ harmonicPrimes (16^(a+t)) - harmonicPrimes (16^a) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hprev := ih (by omega)
      have hn := hc (a+t) (by omega) (by omega)
      push_cast
      rw [show a + (t+1) = a+t+1 by omega]
      linarith
  have h := grow (b-a) le_rfl
  rw [Nat.add_sub_of_le hab] at h
  simpa [c, div_eq_mul_inv, mul_comm] using h

#print axioms harmonic_pow_block
#print axioms harmonic_pow_step_eventually

theorem prime_power_band {A B : ℕ} (hA : 1 ≤ A) (hAB : A < B) :
    ∀ᶠ J : ℕ in atTop,
      ((B-A:ℕ):ℝ) / (16 * (B:ℝ)) ≤ harmonicPrimes (16^(B*J)) - harmonicPrimes (16^(A*J)) := by
  obtain ⟨a₀,ha₀⟩ := eventually_atTop.mp harmonic_pow_step_eventually
  filter_upwards [eventually_ge_atTop (max 1 a₀)] with J hJ
  have hJ1 : 1 ≤ J := (le_max_left _ _).trans hJ
  have hJ0 : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hJmul : J ≤ A*J := by
    simpa using (Nat.mul_le_mul_right J hA)
  have haJ : a₀ ≤ A*J := (le_max_right _ _).trans (hJ.trans hJmul)
  have habJ : A*J ≤ B*J := Nat.mul_le_mul_right J hAB.le
  have hbJ : 0 < B*J := Nat.mul_pos (by omega) (by omega)
  have h := harmonic_pow_block habJ hbJ (fun j hj => ha₀ j (haJ.trans hj))
  have he : ((B*J-A*J:ℕ):ℝ)/(16*((B*J:ℕ):ℝ)) =
      ((B-A:ℕ):ℝ)/(16*(B:ℝ)) := by
    rw [← Nat.sub_mul, Nat.cast_mul, Nat.cast_mul]
    have hB0 : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
    field_simp
  rwa [he] at h

#print axioms prime_power_band

end JSP269.PrimeBandsDot

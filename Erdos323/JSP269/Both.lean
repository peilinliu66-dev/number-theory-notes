/-
Erdős 323. Aggregation of the two parts with the only remaining
hypothesis explicitly quantified for exponents k ≥ 3.
-/
import JSP269.Squares
import JSP269.Exceptional

noncomputable section
open Finset Filter Real Asymptotics
open scoped Classical
namespace JSP269

theorem singles {k : ℕ} (hk : 0 < k) :
    (fun (x : ℕ) ↦ (x : ℝ) ^ ((1 : ℝ) / (k : ℝ))) =O[atTop]
      (fun (x : ℕ) ↦ (f k 1 x : ℝ)) := by
  apply IsBigO.of_bound 2
  filter_upwards [choose_scale k 1 1 hk one_pos] with x hx
  obtain ⟨P,_,_,hlo,hhi⟩ := hx
  have hi : Set.InjOn (value k) (box P 1 : Set (Fin 1 → ℕ)) := by
    intro a ha b hb he
    have he' : a 0 ^ k = b 0 ^ k := by simpa [value] using he
    funext i
    rw [Subsingleton.elim i 0]
    exact Nat.pow_left_injective hk.ne' he'
  have hcard := represented hlo
  unfold values at hcard
  rw [card_image_of_injOn hi, box_card, pow_one] at hcard
  have hh : x ≤ (2*P)^k := by simpa [mul_pow] using hhi
  have h₁ : (x:ℝ) ≤ (2*(P:ℝ))^k := by exact_mod_cast hh
  have h₂ := Real.rpow_le_rpow (Nat.cast_nonneg _) h₁
    (show (0:ℝ) ≤ 1/(k:ℝ) by positivity)
  rw [←Real.rpow_natCast_mul (by positivity),show (k:ℝ)*(1/k) = 1 by field_simp,
      Real.rpow_one] at h₂
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),Nat.abs_cast]
  exact h₂.trans (by exact_mod_cast Nat.mul_le_mul_left 2 hcard)

theorem critical_one (ε : ℝ) (hε : 0 < ε) :
    (fun (x : ℕ) ↦ (x : ℝ) ^ (1 - ε)) =O[atTop] (fun (x : ℕ) ↦ (f 1 1 x : ℝ)) := by
  apply IsBigO.trans _ (singles (k:=1) one_pos)
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop 1] with x hx
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),one_mul]
  apply rpow_le_rpow_of_exponent_le (by exact_mod_cast hx)
  simp [hε.le]

theorem erdos_323_of_offPolynomial (h : ∀ r : ℕ, 0 < r → OffPolynomial r) :
    (∀ k ≥ 1, ∀ ε > (0 : ℝ),
      (fun (x : ℕ) ↦ (x : ℝ) ^ (1 - ε)) =O[atTop] (fun (x : ℕ) ↦ (f k k x : ℝ))) ∧
    (∀ k m : ℕ, 1 ≤ m → m < k →
      (fun (x : ℕ) ↦ (x : ℝ) ^ ((m : ℝ) / (k : ℝ))) =O[atTop] (fun (x : ℕ) ↦ (f k m x : ℝ))) := by
  have H (r : ℕ) : SignedEstimate r := by
    rcases r.eq_zero_or_pos with rfl|hr
    · exact squares
    · exact signed_of_offPolynomial (h r hr)
  constructor
  · rintro (_|_|r) hk
    · omega
    · exact critical_one
    · exact critical_of_estimate (H r)
  · rintro (_|_|r) m hm hmk
    · omega
    · omega
    · exact subcritical_of_estimate (H r) hm hmk

#print axioms JSP269.erdos_323_of_offPolynomial
end JSP269


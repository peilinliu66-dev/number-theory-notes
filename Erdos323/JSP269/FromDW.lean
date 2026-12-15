/-
Erdős 323 · interface to a single sign pattern of Davidson and Wooley, Lemma 4.1.
The input is an explicit hypothesis. This file does not prove Lemma 4.1.
-/
import JSP269.Both

noncomputable section
open Finset Filter Real Asymptotics
open scoped Classical
namespace JSP269

/-- A signed level on a tuple of length k = r + 2. The first coordinate
of the polynomial in 'good' is y, followed by the r+1 coordinates of x. -/
def level {r : ℕ} (z : (Fin (r+1) → ℕ) × ℕ) : ℤ :=
  (value (r+2) z.1 : ℤ) - (z.2 : ℤ)^(r+2)

/-- Only nonnegative coordinates and integral levels are needed. The threshold,
constant and exceptional polynomial are uniform in n. -/
def DWBound (r : ℕ) : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∃ q : MvPolynomial (Fin (r+2)) ℚ, q ≠ 0 ∧
    ∃ C : ℝ, ∀ᶠ P : ℕ in atTop, ∀ n : ℤ,
      ((((box P (r+1)) ×ˢ range P).filter fun z =>
        level z = n ∧ good q z).card : ℝ) ≤ C * (P:ℝ)^((2:ℝ)/d)

theorem offPolynomial_of_dw {r : ℕ} (h : DWBound r) : OffPolynomial r := by
  intro δ hδ
  obtain ⟨d, hd⟩ := exists_nat_gt (max (2:ℝ) (2/δ))
  have hd2 : 2 ≤ d := by
    exact_mod_cast (le_max_left (2:ℝ) (2/δ)).trans hd.le
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlt : (2:ℝ)/d < δ := by
    rw [div_lt_iff₀ hd0, mul_comm]
    exact (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hd)
  obtain ⟨q, hq, C, hu⟩ := h d hd2
  have hlim : Tendsto (fun P : ℕ => (P:ℝ)^(δ-2/d)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop
  refine ⟨q, hq, ?_⟩
  filter_upwards [hu, hlim.eventually (eventually_ge_atTop C),
      eventually_ge_atTop 1] with P hP hc h1
  intro b t _
  have hpos : 0 < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  refine le_trans ?_ ((hP ((b:ℤ) - (t:ℤ)^(r+2))).trans
    ((mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (Nat.cast_nonneg P) ((2:ℝ)/d))).trans_eq ?_))
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro z hz
    obtain ⟨hbox, he, hg⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hbox, ?_, hg⟩
    have he' : (t:ℤ)^(r+2) + (value (r+2) z.1 : ℤ) =
        (z.2:ℤ)^(r+2) + (b:ℤ) := by exact_mod_cast he
    unfold level
    omega
  · rw [← Real.rpow_add hpos, sub_add_cancel]

/-- Conditional reduction of both original questions. -/
theorem erdos_323_of_dw (h : ∀ r : ℕ, 0 < r → DWBound r) :
    (∀ k ≥ 1, ∀ ε > (0 : ℝ),
      (fun (x : ℕ) ↦ (x : ℝ) ^ (1 - ε)) =O[atTop] (fun (x : ℕ) ↦ (f k k x : ℝ))) ∧
    (∀ k m : ℕ, 1 ≤ m → m < k →
      (fun (x : ℕ) ↦ (x : ℝ) ^ ((m : ℝ) / (k : ℝ))) =O[atTop] (fun (x : ℕ) ↦ (f k m x : ℝ))) :=
  erdos_323_of_offPolynomial fun r hr => offPolynomial_of_dw (h r hr)

#print axioms JSP269.erdos_323_of_dw
end JSP269

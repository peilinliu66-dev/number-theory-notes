/-
Height of a ratio of two absolute logarithmic Jacobians via the prices
at the same actual places. Adapted from the local cost estimate in
Peilin Liu's JSP737 and OpenAI's Vojta arithmetic Jacobian framework.
-/
import JSP737.Basic
import OAI.NumberTheory.ABC.HeightBounds
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import Mathlib.Tactic.Ring

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open NumberField Real
open scoped Classical
noncomputable section
namespace JSP269.Scale
def covers (M : ℕ) (z : ℚ) : Prop :=
  ∀ w : FinPlace ℚ, w.abv (M : ℚ) = 1 → w.abv z = 1

lemma covers_of_dvd {M A : ℕ} {z : ℚ} (h : covers A z) (hd : A ∣ M) :
    covers M z := fun w hw => h w (ShortDivisors.unit_of_dvd w hw hd)

lemma cover_small {z : ℚ} (h : z ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ log M ≤ 2 * height z ∧ covers M z := by
  have h₁ : 0 < z.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr h)
  have h₂ := z.den_pos
  refine ⟨z.num.natAbs*z.den,by positivity,?_,?_⟩
  · rw [height_eq,Module.finrank_self,Rat.logHeight₁_eq_log_max,
      Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    simp only [Nat.cast_one,div_one]
    have ha := log_le_log (by positivity : (0:ℝ) < z.num.natAbs)
      (Nat.cast_le.mpr (le_max_left z.num.natAbs z.den))
    have hb := log_le_log (by positivity : (0:ℝ) < z.den)
      (Nat.cast_le.mpr (le_max_right z.num.natAbs z.den))
    linarith
  intro w hw
  have ha := ShortDivisors.unit_of_dvd w hw (dvd_mul_right _ _)
  have hb := ShortDivisors.unit_of_dvd w hw (dvd_mul_left _ _)
  have ha' : w.abv (z.num : ℚ) = 1 := by
    rcases Int.natAbs_eq z.num with h₁' | h₁'
    · rw [h₁',Int.cast_natCast]; exact ha
    · rw [h₁',Int.cast_neg,w.abv.map_neg,Int.cast_natCast]; exact ha
  exact (congrArg w.abv z.num_div_den.symm).trans (by rw [map_div₀,ha',hb,div_one])

variable {I : Type}

lemma penalty_window (y : I → ℚ) {M : ℕ} (hM : 0 < M) (h : ∀ i, covers M (y i))
    (v : Place ℚ) :
    0 ≤ penalty v y ∧
    penalty v y ≤ Gauge.arch v (log M) - log (v.abv (M : ℚ)) := by
  cases v with
  | inf w =>
    have hw : w.val (M : ℚ) = M := w.map_natCast M
    unfold penalty
    split <;> simp [Gauge.arch,step,hw]
  | fin w =>
    simp only [Gauge.arch,Gauge.isArch_place,Place.not_isInf_fin,ite_false,
      Place.abv_fin,zero_sub]
    by_cases hw : w.abv (M : ℚ) = 1
    · simp [penalty, hw, fun i => h i w hw]
    · unfold penalty
      split
      · exact ⟨le_rfl,neg_nonneg.mpr (Real.log_nonpos (w.abv.nonneg _)
          (by simpa using w.abv_le_one (M : 𝓞 ℚ)))⟩
      · exact ⟨div_nonneg (log_nonneg (by exact_mod_cast w.resPrime.property.one_le))
          (Nat.cast_nonneg _),ShortDivisors.step_bound w hM hw⟩

def winner (j : Bool → ℚ) (v : Place ℚ) : Bool := decide (v.abv (j false) ≤ v.abv (j true))

lemma max_measure (j : Bool → ℚ) (v : Place ℚ) :
    v.abv (j (winner j v)) = max (v.abv (j true)) (v.abv (j false)) := by
  unfold winner
  by_cases h : v.abv (j false) ≤ v.abv (j true)
  · simp [h]
  · simp [h,max_eq_right (le_of_not_ge h)]

theorem paid_pair (j : Bool → ℚ) (y : Bool → I → ℚ)
    {M : ℕ} (hM : 0 < M) (h : ∀ b i, covers M (y b i)) :
    height (j true / j false) - log M ≤ ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (j (winner j v))) - penalty v (y (winner j v))) := by
  let P := fun v : Place ℚ => penalty v (y (winner j v))
  have h₀ := (Gauge.hasMean_arch (P := Place ℚ) (log M)).sub (Gauge.hasMean_log (M : ℚ))
  rw [sub_zero] at h₀
  have h₁ := fun v => penalty_window _ hM (h (winner j v)) v
  have hp : Gauge.Light P :=
    Gauge.light_squeeze Gauge.light_zero h₀.light (fun v => (h₁ v).1) (fun v => (h₁ v).2)
  have hprice : Gauge.mean P ≤ log M := hp.hasMean.le h₀ (fun v => (h₁ v).2)
  simp_rw [max_measure]
  exact (sub_le_sub_left hprice _).trans_eq
    ((OAI.NumberTheory.ABC.hasMean_height_div (j true) (j false)).sub hp.hasMean).eq.symm

end JSP269.Scale


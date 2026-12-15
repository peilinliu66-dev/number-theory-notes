/-
A weighted integral projection argument.  The extra factor in the
coordinate bound is only the (fixed) dimension of the row space.
-/
import JSP269.Sat
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

open Module Matrix Finset
open scoped Classical
noncomputable section

namespace JSP269.Vertical
variable {I J : Type} [Fintype I] [DecidableEq I]

lemma cube_le_det (A : Matrix I I ℤ) (hn : A.det ≠ 0) (R : I → ℝ)
    (hR : ∀ i, 0 < R i)
    (hs : ∀ v : I → ℤ, (∀ i, |((v ᵥ* A) i : ℝ)| ≤ R i) → v ᵥ* A = 0) :
    (∏ i, R i) ≤ |(A.det : ℝ)| := by
  let F := Matrix.toLin' Aᵀ
  have hf : Function.Injective F :=
    Matrix.mulVec_injective_of_det_ne_zero (by rw [Matrix.det_transpose]; exact hn)
  have hcard : A.det.natAbs = Nat.card ((I → ℤ) ⧸ F.range) := by
    have h := Submodule.natAbs_det_equiv F.range (LinearEquiv.ofInjective F hf)
    change (LinearMap.det (Matrix.toLin' Aᵀ)).natAbs = _ at h
    rwa [LinearMap.det_toLin',Matrix.det_transpose] at h
  have : Finite ((I → ℤ) ⧸ F.range) :=
    Nat.finite_of_card_ne_zero (by rw [← hcard]; exact Int.natAbs_ne_zero.mpr hn)
  let d : I → ℕ := fun i => ⌊R i⌋₊ + 1
  let f : ((i : I) → Fin (d i)) → I → ℤ := fun v i => ((v i).val : ℤ)
  have hx (v : (i : I) → Fin (d i)) (i : I) :
      0 ≤ (f v i : ℝ) ∧ (f v i : ℝ) ≤ R i := by
    simp only [f,Int.cast_natCast]
    exact ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr
      (Nat.le_of_lt_succ (v i).isLt)).trans (Nat.floor_le (hR i).le)⟩
  have hu : Function.Injective (F.range.mkQ ∘ f) := by
    intro v w he
    obtain ⟨z,hz⟩ := (Submodule.Quotient.eq F.range).mp he
    change (Aᵀ *ᵥ z) = f v - f w at hz
    rw [Matrix.mulVec_transpose] at hz
    have h := hs z (by
      intro i
      rw [hz,Pi.sub_apply,Int.cast_sub,abs_le]
      exact ⟨by linarith [(hx v i).1,(hx w i).2],by linarith [(hx v i).2,(hx w i).1]⟩)
    rw [hz] at h
    have he' := sub_eq_zero.mp h
    funext i
    exact Fin.ext (Int.ofNat_injective (congrFun he' i))
  have hc := Nat.card_le_card_of_injective _ hu
  rw [← hcard,Nat.card_eq_fintype_card,Fintype.card_pi] at hc
  simp only [Fintype.card_fin] at hc
  have h' : (∏ i, R i) ≤ ∏ i, (d i : ℝ) := by
    apply Finset.prod_le_prod₀ (fun i _ => (hR i).le)
    intro i _
    simpa [d] using (Nat.lt_floor_add_one (R i)).le
  rw [← Nat.cast_prod] at h'
  exact h'.trans ((Nat.cast_le.mpr hc).trans_eq (by rw [Nat.cast_natAbs,Int.cast_abs]))

lemma swap_minor (V : Matrix I J ℤ) (e : I → J) (v : I → ℤ) (j : J) :
    minor V e * (v ᵥ* V) j =
      ∑ i, (v ᵥ* V) (e i) * minor V (Function.update e i j) := by
  let A := V.submatrix id e
  let b := V.col j
  have h := Matrix.dotProduct_mulVec v A (Matrix.cramer A b)
  rw [Matrix.mulVec_cramer,dotProduct_smul,smul_eq_mul] at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  have ha : A.updateCol i b = V.submatrix id (Function.update e i j) := by
    ext k l
    by_cases hl : l = i <;> simp [hl,A,b,Matrix.col]
  rw [Matrix.cramer_apply,ha]
  rfl

lemma max_to_swap (B : J → ℝ) (hB : ∀ j, 0 < B j)
    (V : Matrix I J ℤ) (e : I → J)
    (hm : ∀ e' : I → J, |((minor V e' : ℤ) : ℝ)| / (∏ i, B (e' i)) ≤
      |((minor V e : ℤ) : ℝ)| / (∏ i, B (e i))) (i : I) (j : J) :
    |((minor V (Function.update e i j) : ℤ) : ℝ)| * B (e i) ≤
      |((minor V e : ℤ) : ℝ)| * B j := by
  have h := (div_le_div_iff₀
    (prod_pos (s := univ) (fun l _ => hB (Function.update e i j l)))
    (prod_pos (s := univ) (fun l _ => hB (e l)))).mp (hm (Function.update e i j))
  rw [← Finset.mul_prod_erase _ (fun l => B (e l)) (mem_univ i),
      ← Finset.mul_prod_erase _ (fun l => B (Function.update e i j l)) (mem_univ i)] at h
  have he : (∏ l ∈ univ.erase i, B (Function.update e i j l)) =
      (∏ l ∈ univ.erase i, B (e l)) := prod_congr rfl
        fun l hl => by rw [Function.update_of_ne (mem_erase.mp hl).1]
  rw [he,Function.update_self,← mul_assoc,← mul_assoc] at h
  exact le_of_mul_le_mul_right h (prod_pos (fun l _ => hB (e l)))

variable [Fintype J]
theorem volume (B : J → ℝ) (hB : ∀ j, 0 < B j)
    (V : Matrix I J ℤ) (hn : ∃ e : I → J, minor V e ≠ 0)
    (C : ℝ) (hC : 0 < C)
    (hs : ∀ v : I → ℤ, (∀ j, |((v ᵥ* V) j : ℝ)| ≤
      B j * ((Fintype.card I : ℝ) * C)) → v ᵥ* V = 0) :
    ∃ e : I → J, C ^ Fintype.card I * (∏ i, B (e i)) ≤
      |((minor V e : ℤ) : ℝ)| := by
  obtain ⟨e₀,h₀⟩ := hn
  let f := fun e : I → J => |((minor V e : ℤ) : ℝ)| / (∏ i, B (e i))
  obtain ⟨e,_,hm⟩ := exists_max_image univ f ⟨e₀,mem_univ _⟩
  have he : minor V e ≠ 0 := by
    have hp : 0 < f e₀ := div_pos
      (abs_pos.mpr (Int.cast_ne_zero.mpr h₀)) (prod_pos (fun _ _ => hB _))
    have h := hp.trans_le (hm e₀ (mem_univ _))
    intro hz
    simp [f,hz] at h
  refine ⟨e, ?_⟩
  have h := cube_le_det (V.submatrix id e) he (fun i => C * B (e i))
    (fun i => mul_pos hC (hB _)) (by
      intro v hv
      have h := hs v (by
        intro j
        have hn : 0 < |((minor V e : ℤ) : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr he)
        apply le_of_mul_le_mul_left _ hn
        rw [← abs_mul,← Int.cast_mul,swap_minor,Int.cast_sum]
        apply (abs_sum_le_sum_abs _ _).trans
        apply le_trans (b := ∑ _i : I, C * (|((minor V e : ℤ) : ℝ)| * B j))
        · refine sum_le_sum fun i _ => ?_
          rw [Int.cast_mul,abs_mul]
          have h' := max_to_swap B hB V e (fun g => hm g (mem_univ _)) i j
          exact (mul_le_mul_of_nonneg_right (hv i) (abs_nonneg _)).trans (by
            rw [mul_assoc,mul_comm (B (e i))]
            exact mul_le_mul_of_nonneg_left h' hC.le)
        · simp only [sum_const,card_univ,nsmul_eq_mul]
          exact le_of_eq (by ring))
      exact funext fun i => congrFun h (e i))
  rw [prod_mul_distrib,prod_const,card_univ] at h
  exact h

end JSP269.Vertical

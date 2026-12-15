/-
A family of tuples on one arithmetic level, and the corresponding
identity on all the specialized differential rows.
-/
import JSP269.UChart

noncomputable section
open Module Matrix Finset Real Filter KaehlerDifferential
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open JSP269.Scale
open scoped Classical

namespace JSP269.Vertical
variable {u : Ultrafilter ℕ} {I T : Type} [Fintype I] [DecidableEq I]
variable {K : Type} [Field K] [CharZero K] {m k : ℕ}

abbrev Slots (T : Type) (m : ℕ) := Option (T × Fin m)

def RowOK (k P : ℕ) (δ : ℝ) (B x : Fin m → ℕ) : Prop :=
  (∀ i, 0 < x i ∧ x i ≤ B i) ∧
  ∀ v : Fin m → ℤ, (∑ i, (x i : ℤ) ^ (k - 1) * v i) = 0 →
    (∀ i, |(v i : ℝ)| ≤ (B i : ℝ) * (P : ℝ) ^ δ) → v = 0

def Layer (k P : ℕ) (δ : ℝ) (B : Fin m → ℕ) (x : Slots T m → ℕ) : Prop :=
  (0 < x none ∧ x none ≤ P ^ (k+1)) ∧
  (∀ i, 0 < B i ∧ B i ≤ P) ∧
  ∀ t, RowOK k P δ B (fun i => x (some (t,i))) ∧
    ∑ i, (x (some (t,i))) ^ k = x none

def tangent (k : ℕ) (x : Slots T m → ℕ) (v : Slots T m → ℚ) : Prop :=
  ∀ t, ∑ j, (k : ℚ) * (x (some (t,j)) : ℚ) ^ (k-1) * v (some (t,j)) = v none

omit [Fintype I] [DecidableEq I] in
lemma ev_kernel (φ : K →+* U u)
    (b : Basis I K Ω[K⁄ℚ]) (g : Slots T m → K) (x : ℕ → Slots T m → ℕ)
    (hx : ∀ j, (Ultrafield.mk (fun n => (x n j : ℚ)) : U u) = φ (g j))
    (hy : ∀ t : T, ∑ j, g (some (t,j)) ^ k = g none) (i : I) (t : T) :
    ∀ᶠ n in u, ∑ j, (k : ℚ) * (x n (some (t,j)) : ℚ) ^ (k-1) *
        evRows φ (fieldRows b g) n i (some (t,j)) = evRows φ (fieldRows b g) n i none := by
  have h := congrArg (D ℚ K) (hy t)
  rw [map_sum] at h
  have hh := congrArg (b.coord i) h
  simp only [map_sum,Derivation.leibniz_pow,map_nsmul,map_smul,smul_eq_mul,
    nsmul_eq_mul,←mul_assoc] at hh
  let a (j : Fin m) : ℕ → ℚ := fun n => x n (some (t,j))
  let r (s) : ℕ → ℚ := evalK φ (fieldRows b g i s)
  let w : ℕ → ℚ := ∑ j, (k : ℕ → ℚ) * a j ^ (k-1) * r (some (t,j))
  have hw : (Ultrafield.mk w : U u) = Ultrafield.mk (r none) := by
    have ha (j) : (Ultrafield.mk (a j) : U u) = φ (g (some (t,j))) := hx _
    have hr (s) : (Ultrafield.mk (r s) : U u) = φ (b.coord i (D ℚ K (g s))) :=
      Ultrafield.mk_rep _
    unfold w
    simp only [map_sum,map_mul,map_pow,map_natCast,ha,hr]
    simpa only [map_sum,map_mul,map_pow,map_natCast] using congrArg φ hh
  filter_upwards [Ultrafield.mk_eq_mk.mp hw] with n hn
  simpa only [w,r,a,Finset.sum_apply,Pi.mul_apply,Pi.natCast_apply,Pi.pow_apply,evRows,
    Matrix.of_apply] using hn

omit [DecidableEq I] in
lemma tangent_combination (x : Slots T m → ℕ) (M : Matrix I (Slots T m) ℚ)
    (h : ∀ i, tangent k x (M i))
    (v : Slots T m → ℤ) (hv : ∃ a : I → ℚ, ∀ j, (v j : ℚ) = ∑ i, a i * M i j) :
    tangent k x (fun j => (v j : ℚ)) := by
  obtain ⟨a,ha⟩ := hv
  intro t
  simp only [ha,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←h i t,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

def widths (P : ℕ) (B : Fin m → ℕ) : Slots T m → ℝ
  | none => (P:ℝ)⁻¹
  | some (_,i) => B i

lemma safe_kernel {P : ℕ} (hp : 1 < P) (hk : 0 < k)
    {δ : ℝ} {B : Fin m → ℕ} {x : Slots T m → ℕ} (hx : Layer k P δ B x)
    (v : Slots T m → ℤ) (ht : tangent k x (fun j => (v j : ℚ)))
    {D : ℝ} (hd : D ≤ (P:ℝ) ^ δ) (hd' : D < P)
    (hv : ∀ j, |(v j : ℝ)| ≤ widths P B j * D) :
    v = 0 := by
  have hn : v none = 0 := by
    have h : 0 < (P:ℝ) := by positivity
    have hl : |(v none : ℝ)| < 1 := (hv none).trans_lt (by
      rw [widths,inv_mul_lt_iff₀ h,mul_one]; exact hd')
    by_contra ne
    have hz : (1:ℝ) ≤ |(v none:ℝ)| := by exact_mod_cast (Int.one_le_abs ne)
    exact hl.not_ge hz
  funext j
  rcases j with _ | ⟨t,j⟩
  · exact hn
  have hsum := ht t
  simp only [hn,Int.cast_zero] at hsum
  simp_rw [mul_assoc] at hsum
  rw [←mul_sum] at hsum
  have hsum' := (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast hk.ne')
  have h : (fun i => v (some (t,i))) = 0 := by
    refine (hx.2.2 t).1.2 _ ?_ (fun i => (hv _).trans ?_)
    · exact_mod_cast hsum'
    · exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
  exact congrFun h j


lemma layer_pos {P : ℕ} {δ : ℝ} {B : Fin m → ℕ} {x : Slots T m → ℕ}
    (hx : Layer k P δ B x) (j : Slots T m) : 0 < x j := by
  rcases j with _ | ⟨t,i⟩
  · exact hx.1.1
  · exact ((hx.2.2 t).1.1 i).1

lemma layer_upper {P : ℕ} (hp : 1 < P) {δ : ℝ} {B : Fin m → ℕ} {x : Slots T m → ℕ}
    (hx : Layer k P δ B x) (j : Slots T m) : x j ≤ P ^ (k+1) := by
  rcases j with _ | ⟨t,i⟩
  · exact hx.1.2
  · exact (((hx.2.2 t).1.1 i).2.trans (hx.2.1 i).2).trans (Nat.le_self_pow (by omega) _)

lemma widths_pos {P : ℕ} (hp : 1 < P) {B : Fin m → ℕ}
    (hb : ∀ i, 0 < B i ∧ B i ≤ P) (j : Slots T m) : 0 < widths P B j := by
  rcases j with _ | ⟨t,i⟩
  · simp [widths];omega
  · exact Nat.cast_pos.mpr (hb i).1

lemma layer_bill {P : ℕ} (hp : 1 < P) {δ : ℝ} {B : Fin m → ℕ} {x : Slots T m → ℕ}
    (hx : Layer k P δ B x) (A : Matrix I (Slots T m) ℚ) (e : I → Slots T m)
    (hne : minor A e ≠ 0) :
    (bill x e : ℝ) ≤ (P:ℝ) ^ (k+2) * ∏ i, widths P B (e i) := by
  have hinj : Function.Injective e := by
    intro i j hij
    by_contra h
    exact hne (Matrix.det_zero_of_column_eq h (by intro l; simp [hij]))
  let f : I → ℝ := fun i => if e i = none then (P:ℝ) ^ (k+2) else 1
  have h₁ (i : I) : (x (e i) : ℝ) ≤ f i * widths P B (e i) := by
    unfold f
    rcases hi : e i with _ | ⟨t,j⟩
    · simp only [if_true,widths]
      rw [pow_succ,mul_assoc,mul_inv_cancel₀ (show (P:ℝ) ≠ 0 by positivity),mul_one]
      exact_mod_cast hx.1.2
    · simp only [Option.some_ne_none,if_false,one_mul,widths]
      exact_mod_cast ((hx.2.2 t).1.1 j).2
  have h₂ : (∏ i, f i) ≤ (P:ℝ) ^ (k+2) := by
    by_cases h : ∃ i, e i = none
    · obtain ⟨i,hi⟩ := h
      have he : f = fun j => if j = i then (P:ℝ) ^ (k+2) else 1 := by
        funext j; simp [f,←hi,hinj.eq_iff]
      simp [he]
    · push Not at h
      simp [f,h]
      exact one_le_pow₀ (by exact_mod_cast hp.le)
  rw [bill,Nat.cast_prod]
  refine (prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => h₁ i)).trans ?_
  rw [prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right h₂ (prod_pos (fun _ _ => widths_pos hp hx.2.1 _)).le

end JSP269.Vertical

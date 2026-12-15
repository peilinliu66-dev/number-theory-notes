/-
Copyright 2025 The Formal Conjectures Authors.
Licensed under Apache 2.0, https://www.apache.org/licenses/LICENSE-2.0
The definition f and both conclusions follow ErdosProblems/323.lean.
This is a reduction with an explicit hypothesis for each exponent k ≥ 2.
-/
import JSP269.Transfer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Ring.Abs

noncomputable section
open Finset Filter Real Asymptotics
open scoped Classical

namespace JSP269

def f (k m x : ℕ) : ℕ :=
  { n : ℕ | n ≤ x ∧ ∃ (v : Fin m → ℕ), n = ∑ i, v i ^ k }.ncard

theorem represented {k m P x : ℕ} (h : m * P^k ≤ x) :
    (values k P m).card ≤ f k m x := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ ((Set.finite_Iic x).subset (fun n hn => hn.1))
  intro n hn
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
  refine ⟨?_, z, rfl⟩
  have he (i : Fin m) : z i < P := mem_range.mp (Fintype.mem_piFinset.mp hz i)
  apply le_trans _ h
  simpa [value] using sum_le_sum (s := univ) (fun i _ => Nat.pow_le_pow_left (he i).le k)

/-- Choose the largest P with m P^k ≤ x, using a purely natural cutoff. -/
theorem choose_scale (k m N : ℕ) (hk : 0 < k) (hm : 0 < m) :
    ∀ᶠ x : ℕ in atTop, ∃ P : ℕ, N ≤ P ∧ 0 < P ∧ m * P^k ≤ x ∧
      x ≤ m * 2^k * P^k := by
  filter_upwards [eventually_ge_atTop (m*(N+1)^k)] with x hx
  have aux (p : ℕ) (hp : m*p^k ≤ x) : p ≤ x :=
    (Nat.le_self_pow (by omega) p).trans ((Nat.le_mul_of_pos_left _ hm).trans hp)
  let S := (range (x+1)).filter (fun p => m*p^k ≤ x)
  have mem (p : ℕ) (hp : m*p^k ≤ x) : p ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (aux p hp)),hp⟩
  have hs : S.Nonempty := ⟨N+1,mem _ hx⟩
  let P := S.max' hs
  have hP : N+1 ≤ P := le_max' S _ (mem _ hx)
  have hmax : x < m * (P+1)^k := lt_of_not_ge fun e =>
    (Nat.lt_succ_self P).not_ge (le_max' S _ (mem _ e))
  refine ⟨P,by omega,by omega,(mem_filter.mp (max'_mem S hs)).2,hmax.le.trans ?_⟩
  rw [Nat.mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- Single remaining signed level-set estimate. The fraction of discarded
positive tuples may be 1/2, and the excluded last coordinates may depend
on the positive tuple and the box, with bounded cardinality. -/
def SignedEstimate (r : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ D : ℕ, ∀ᶠ P : ℕ in atTop,
    ∃ B : ℕ, (B : ℝ) ≤ (P:ℝ)^δ ∧ Nonempty (Block (r+2) P r D B)

theorem critical_of_estimate {r : ℕ} (h : SignedEstimate r) (ε : ℝ) (hε : 0 < ε) :
    (fun (x : ℕ) ↦ (x : ℝ) ^ (1 - ε)) =O[atTop]
      (fun (x : ℕ) ↦ (f (r+2) (r+2) x : ℝ)) := by
  let k := r + 2
  have hk : 0 < k := by unfold k; omega
  obtain ⟨D,hD⟩ := h ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 hD
  let C : ℝ := (k:ℝ) * 2^k
  apply IsBigO.of_bound (C * 4 * ((D:ℝ)^k + k))
  filter_upwards [choose_scale k k N hk hk,eventually_ge_atTop 1] with x he hx
  obtain ⟨P,hP,hP0,hlo,hhi⟩ := he
  obtain ⟨B,hB,⟨H⟩⟩ := hN _ hP
  have ht := H.critical hP0
  have hz := represented hlo
  have hp : P ≤ x := (Nat.le_self_pow (by omega) P).trans
    ((Nat.le_mul_of_pos_left _ hk).trans hlo)
  have hxx : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0:ℝ) < x := by linarith
  have hb' := hB.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hp) hε.le)
  have h₁ : (P:ℝ)^k ≤ 4 * (f k k x:ℝ) * ((D:ℝ)^k + k * (B:ℝ)) := by
    exact_mod_cast ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hz))
  have h₂ : (x:ℝ) ≤ C * (P:ℝ)^k := by unfold C; exact_mod_cast hhi
  have hc : 0 ≤ C := by unfold C; positivity
  have h₃ : (D:ℝ)^k + k * (B:ℝ) ≤ ((D:ℝ)^k + k) * (x:ℝ)^ε := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_rpow hxx hε.le))
      (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg k))
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Nat.abs_cast]
  rw [Real.rpow_sub hx0, Real.rpow_one, div_le_iff₀ (by positivity)]
  refine h₂.trans ((mul_le_mul_of_nonneg_left h₁ hc).trans ?_)
  have hf := mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ 4 * f k k x)
  exact (mul_le_mul_of_nonneg_left hf hc).trans_eq (by change _ = C * 4 * ((D:ℝ)^k + k) * (f k k x:ℝ) * (x:ℝ)^ε; ring)

theorem subcritical_of_estimate {r m : ℕ} (h : SignedEstimate r)
    (hm : 1 ≤ m) (hmk : m < r+2) :
    (fun (x : ℕ) ↦ (x : ℝ) ^ ((m : ℝ) / ((r+2:ℕ) : ℝ))) =O[atTop]
      (fun (x : ℕ) ↦ (f (r+2) m x : ℝ)) := by
  obtain _ | s := m
  · omega
  let k := r + 2
  have hk : 0 < k := by unfold k; omega
  obtain ⟨D,hD⟩ := h 1 one_pos
  obtain ⟨N,hN⟩ := eventually_atTop.1 hD
  let C : ℝ := ((s+1:ℕ):ℝ) * 2^k
  let d := s+1
  let e := (d:ℝ) / k
  have hc : 0 ≤ C := by unfold C; positivity
  have he : 0 ≤ e := by unfold e; positivity
  apply IsBigO.of_bound (C^e * 4 * ((D:ℝ)^d + d))
  filter_upwards [choose_scale k (s+1) N hk hm] with x hx
  obtain ⟨P,hP,hP0,hlo,hhi⟩ := hx
  obtain ⟨B,hB,⟨H⟩⟩ := hN _ hP
  obtain ⟨H'⟩ := H.shrink hP0 (by omega : s ≤ r)
  rw [Real.rpow_one] at hB
  have ht := H'.subcritical hk.ne' hP0 (Nat.cast_le.mp hB)
  have hz := represented hlo
  have h₁ : (P:ℝ)^d ≤ 4 * (f k d x:ℝ) * ((D:ℝ)^d + d) := by
    exact_mod_cast ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hz))
  have h₂ : (x:ℝ) ≤ C * (P:ℝ)^k := by unfold C; exact_mod_cast hhi
  have h₃ := Real.rpow_le_rpow (Nat.cast_nonneg _) h₂ he
  rw [Real.mul_rpow hc (by positivity),← Real.rpow_natCast_mul (by positivity),
      show (k:ℝ)*e = d by unfold e; field_simp, Real.rpow_natCast] at h₃
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Nat.abs_cast]
  exact h₃.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ C^e)).trans_eq
    (by change _ = C^e * 4 * ((D:ℝ)^d+d) * (f k d x:ℝ); ring))

#print axioms JSP269.critical_of_estimate
#print axioms JSP269.subcritical_of_estimate
end JSP269

/-
The exact exponent m/k for an arbitrary fixed number m of summands
and all sufficiently large exponents k (no claim about the threshold).
-/
import JSP269.MassU

noncomputable section
open Finset Filter Real Asymptotics
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open scoped Classical
namespace JSP269.Scale

lemma good_mem {m P : ℕ} {v : Fin m → ℕ} (hv : v ∈ good P m) : bulk P v :=
  (mem_filter.mp hv).2

lemma good_count {m P k x : ℕ} (hp : 1 ≤ P) (hm : (2*m^2)^2 ≤ P)
    (hx : m*P^k ≤ x)
    (hc : ∀ v w : Fin m → ℕ, bulk P v → bulk P w → value k v = value k w →
      ∀ i, ∃ j, v i = w j) :
    P^m ≤ 2 * (f k m x * m^m) := by
  let S := good P m
  have hT : (S.image (value k)).card ≤ f k m x := by
    rw [←Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ ((Set.finite_Iic x).subset (fun n hn => hn.1))
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    refine ⟨?_,z,rfl⟩
    refine le_trans ?_ hx
    simpa [value] using sum_le_sum (s := univ) (fun i _ => Nat.pow_le_pow_left ((good_mem hz).1 i).2 k)
  refine (positive_mass m P hp hm).trans (Nat.mul_le_mul_left _ ?_)
  rw [card_eq_sum_card_image (value k) (good P m)]
  have hb (n) (hn : n ∈ S.image (value k)) :
      (S.filter (fun v => value k v = n)).card ≤ m^m := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hn
    let T := univ.image w
    have ht : T.card ≤ m := card_image_le.trans (by simp)
    refine (card_le_card (t := Fintype.piFinset (fun _ : Fin m => T)) ?_).trans ?_
    · intro v hv
      obtain ⟨hv,he⟩ := mem_filter.mp hv
      apply Fintype.mem_piFinset.mpr
      intro i
      obtain ⟨j,hj⟩ := hc v w (good_mem hv) (good_mem hw) he i
      exact mem_image.mpr ⟨j,mem_univ _,hj.symm⟩
    simpa using Nat.pow_le_pow_left ht m
  exact (sum_le_sum hb).trans (by simpa using Nat.mul_le_mul_right (m^m) hT)

theorem large_given_jacobian (jac : BoundedDegreeJacobianBound)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ K : ℕ, ∀ k ≥ K,
      (fun x : ℕ => (x:ℝ)^((m:ℝ)/(k:ℝ))) =O[atTop] (fun x : ℕ => (f k m x : ℝ)) := by
  obtain ⟨N,hN⟩ := uniform_match jac m
  refine ⟨max N (m+1),fun k hk => ?_⟩
  have hk₀ : 0 < k := by omega
  let B : ℝ := m * 2^k
  let e := (m:ℝ)/k
  have he : 0 ≤ e := by unfold e; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  apply IsBigO.of_bound (B^e * 2 * (m:ℝ)^m)
  filter_upwards [choose_scale k m (max N ((2*m^2)^2)) hk₀ hm] with x hs
  obtain ⟨P,hp,hp',hlo,hhi⟩ := hs
  have h₁ : (P : ℝ)^m ≤ 2 * ((f k m x : ℝ) * (m:ℝ)^m) := by
    exact_mod_cast good_count hp' (le_of_max_le_right hp) hlo
      (hN k (le_of_max_le_left hk) P (le_of_max_le_left hp))
  have h₂ : (x:ℝ) ≤ B * (P:ℝ)^k := by unfold B; exact_mod_cast hhi
  have h₃ := Real.rpow_le_rpow (Nat.cast_nonneg _) h₂ he
  rw [Real.mul_rpow hB (by positivity),←Real.rpow_natCast_mul (by positivity),
      show (k:ℝ)*e = (m:ℝ) by unfold e; field_simp, Real.rpow_natCast] at h₃
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Nat.abs_cast]
  exact h₃.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ B^e)).trans_eq
    (by change _ = B^e * 2 * (m:ℝ)^m * (f k m x:ℝ); ring))

end JSP269.Scale
#print axioms JSP269.Scale.uniform_match
#print axioms JSP269.Scale.large_given_jacobian

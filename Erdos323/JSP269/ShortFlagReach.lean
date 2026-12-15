/-
Short flags, §4. Reachable witnesses. For every single-axis replacement the
whole witnessed vector is transported; the product of replacements stays
coprime to the original numerator, even when several representations of
the corresponding integer occur. Only the actually chosen prime matters.
-/
import JSP269.ShortFlagPeel
noncomputable section
open Finset Module
open scoped Classical
namespace JSP269.ShortFlag
variable {m r j : ℕ} {B x y : Fin m → ℕ} {D T U : ℝ} {i : Fin m}

variable {C l : ℕ} {S : Finset (Fin m → ℕ)}
  {p : Fin l → (Fin m → ℕ) → ℕ}

/-- The initial positive integer z is x₀(i), and x(i) = z b / a. The
conditions on a and b are preserved by each prime replacement. -/
def reaches (r j C : ℕ) (i : Fin m) (B : Fin m → ℕ) (D T U : ℝ)
    (S : Finset (Fin m → ℕ)) (p : Fin l → (Fin m → ℕ) → ℕ)
    (t : ℕ) (x : Fin m → ℕ) : Prop :=
  ∃ (w : Fin m → ℤ) (z a b : ℕ),
    0 < z * (w i).natAbs ∧ ((z * (w i).natAbs : ℕ) : ℝ) < U^(C+1) ∧
    a ∣ z ∧ x i * a = z * b ∧ U ^ t ≤ (b : ℝ) ∧
    b.Coprime (z * (w i).natAbs) ∧
    (∀ u : Fin l, t ≤ u.val → ∀ y ∈ S, b.Coprime (p u y)) ∧
    rat (change i (a^r) (b^r) w) ∈ flag r B D T x j

theorem start (hD : 1 ≤ D) (hT : 1 ≤ T) (hx : 0 < x i ∧ x i ≤ B i)
    (havoid : (B i:ℝ)*((B i:ℝ)*D) < U^(C+1))
    {w : Fin m → ℤ} (ha : w i ≠ 0) (he : (∑ u, (x u : ℤ)^r * w u) = 0)
    (hw : ∀ u, |(w u : ℝ)| ≤ (B u : ℝ) * D) :
    reaches r j C i B D T U S p 0 x := by
  refine ⟨w,x i,1,1,Nat.mul_pos hx.1 (Int.natAbs_pos.mpr ha),?_,one_dvd _,rfl,
    by simp, by simp, by simp, ?_⟩
  · rw [Nat.cast_mul]
    have hw' : ((w i).natAbs : ℝ) ≤ (B i : ℝ)*D := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      exact hw i
    exact lt_of_le_of_lt (mul_le_mul (Nat.cast_le.mpr hx.2) hw' (by positivity) (by positivity)) havoid
  · refine flag_mono hD hT r B x (Nat.zero_le j) ?_
    exact Submodule.subset_span ⟨w,by ext; simp [change,rat], he, by simpa using hw⟩

theorem step (hp : ∀ t x, x ∈ S → (p t x).Prime ∧ p t x ∣ x i ∧
      U ≤ (p t x : ℝ) ∧ (p t x : ℝ) ≤ T)
    (hsep : ∀ t t', t ≠ t' → ∀ x ∈ S, ∀ y ∈ S, p t x ≠ p t' y)
    (hU : 1 < U) (t : Fin l) (hx : x ∈ S)
    (hx' : reaches r j C i B D T U S p t x) :
    ∃ Z : ℕ, 0 < Z ∧ (Z : ℝ) < U^(C+1) ∧
      ∀ y ∈ S, stable r B D T y j → bone i (p t) x = bone i (p t) y →
      ¬ p t y ∣ Z → reaches r j C i B D T U S p (t.val+1) y := by
  obtain ⟨w,z,a,b,hz,hC,hd,he,hb,hc,hf,hv⟩ := hx'
  refine ⟨z * (w i).natAbs,hz,hC,?_⟩
  intro y hy hs heq hn
  obtain ⟨_,hdx,_,htx⟩ := hp t x hx
  obtain ⟨hpy,hdy,huy,hty⟩ := hp t y hy
  obtain ⟨hxy,ho⟩ := bone_eq hdx hdy heq
  have hca : b.Coprime a := hc.of_dvd_right (hd.trans (dvd_mul_right _ _))
  have hcx : b.Coprime (p t x) := hf t le_rfl x hx
  have hc' : b.Coprime (p t x * a) := hcx.mul_right hca
  refine ⟨w,z,p t x*a,p t y*b,hz,hC,?_,?_,?_,
    (hpy.coprime_iff_not_dvd.mpr hn).mul_left hc,?_,
    move_change r htx hty hxy ho hs hv⟩
  · apply hc'.symm.dvd_of_dvd_mul_right
    rw [← he]
    exact mul_dvd_mul hdx (dvd_refl _)
  · calc
      _ = y i * p t x * a := by ring
      _ = x i * p t y * a := by rw [hxy]
      _ = p t y * (x i * a) := by ring
      _ = _ := by rw [he]; ring
  · rw [pow_succ', Nat.cast_mul]
    exact mul_le_mul huy hb (pow_nonneg (le_trans zero_le_one hU.le) _) (by positivity)
  · intro u hu v hvs
    apply Nat.Coprime.mul_left _ (hf u (by omega) v hvs)
    exact (Nat.coprime_primes hpy (hp u v hvs).1).mpr
      (hsep t u (by omega) y hy v hvs)

theorem finish (hB : ∀ u, 1 ≤ B u) (hD : 1 ≤ D) (hT : 1 ≤ T) (hU : 1 < U)
    (hx : 0 < x i) (hj : j ≤ m)
    (hdet : (m.factorial : ℝ) * (∏ u, ((B u:ℝ) * (D * (T^r)^m))) <
            (U^l)^r * ((B i:ℝ)*(D*(T^r)^m))) :
    ¬ reaches r j C i B D T U S p l x := by
  rintro ⟨w,z,a,b,_,_,hd,_,hb,hc,_,hv⟩
  have hca : b.Coprime a := hc.of_dvd_right (hd.trans (dvd_mul_right _ _))
  have hcw : b.Coprime (w i).natAbs := hc.of_dvd_right (dvd_mul_left _ _)
  apply hdet.not_ge
  apply le_trans _ (final_bound hB hD hT hx hca hcw hj hv)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb r) (by positivity)

end JSP269.ShortFlag


/-
Short flags, §2. The first m+1 inclusions have an equality. Every short
kernel vector at a point can then be transferred successively along any
chain of single-prime changes through points using the same equality.
No common rational basis or rank needs to be chosen along the chain.
-/
import JSP269.ShortFlagDet
noncomputable section
open Finset Module
open scoped Classical
namespace JSP269.ShortFlag
variable {m r j : ℕ} {B x y : Fin m → ℕ} {D T U : ℝ} {i : Fin m}

def Bad (r : ℕ) (B : Fin m → ℕ) (D : ℝ) (x : Fin m → ℕ) : Prop :=
  ∃ w : Fin m → ℤ, w ≠ 0 ∧ (∑ i, (x i : ℤ) ^ r * w i) = 0 ∧
    ∀ i, |(w i : ℝ)| ≤ (B i : ℝ) * D

def gen (r : ℕ) (B : Fin m → ℕ) (D : ℝ) (x : Fin m → ℕ) : Set (Fin m → ℚ) :=
  {v | ∃ w : Fin m → ℤ, rat w = v ∧ (∑ i, (x i : ℤ) ^ r * w i) = 0 ∧
    ∀ i, |(w i : ℝ)| ≤ (B i : ℝ) * D}

def flag (r : ℕ) (B : Fin m → ℕ) (D T : ℝ) (x : Fin m → ℕ) (j : ℕ) :=
  Submodule.span ℚ (gen r B (D * (T^r)^j) x)

def stable (r : ℕ) (B : Fin m → ℕ) (D T : ℝ) (x : Fin m → ℕ) (j : ℕ) : Prop :=
  flag r B D T x j = flag r B D T x (j+1)

theorem long_active (i₀ : Fin m) (hx : 0 < x i₀) {w : Fin m → ℤ}
    (hw : w ≠ 0) (he : (∑ i, (x i : ℤ)^r * w i) = 0) :
    ∃ i, i ≠ i₀ ∧ w i ≠ 0 := by
  by_contra! hall
  rw [sum_eq_single_of_mem i₀ (mem_univ i₀) (fun u _ hu => by rw [hall u hu,mul_zero])] at he
  apply hw
  ext i
  by_cases hi : i = i₀
  · subst i
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  · exact hall i hi

theorem axis_not_mem (hx : 0 < x i) :
    Pi.single i (1 : ℚ) ∉ Submodule.span ℚ (gen r B D x) := by
  have hz : ∀ v ∈ Submodule.span ℚ (gen r B D x), (∑ u, (x u : ℚ)^r * v u) = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w,rfl,he,_⟩ := hv
      unfold rat
      exact_mod_cast he
    | zero => simp
    | add u v _ _ hu hv => simp [mul_add,sum_add_distrib,hu,hv]
    | smul a v _ hv =>
      simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ a,← mul_sum,hv,mul_zero]
  intro hi
  have h := hz _ hi
  rw [sum_eq_single_of_mem i (mem_univ i) (fun u _ hu => by simp [hu])] at h
  simp only [Pi.single_eq_same,mul_one] at h
  exact (by positivity : 0 < (x i : ℚ)^r).ne' h

theorem flag_mono (hD : 1 ≤ D) (hT : 1 ≤ T) (r : ℕ) (B x : Fin m → ℕ) :
    Monotone (flag r B D T x) := by
  intro a b hab
  refine Submodule.span_mono ?_
  rintro v ⟨w,hw,he,hb⟩
  refine ⟨w,hw,he,fun u => (hb u).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ hT) hab) (by positivity))
    (by positivity)

theorem some_stable (hD : 1 ≤ D) (hT : 1 ≤ T) (r : ℕ) (B x : Fin m → ℕ) :
    ∃ j : Fin (m+1), stable r B D T x j := by
  by_contra! hall
  have low : ∀ n ≤ m+1, n ≤ finrank ℚ (flag r B D T x n) := by
    intro n hn
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have lt := lt_of_le_of_ne (flag_mono hD hT r B x (Nat.le_succ n))
        (show flag r B D T x n ≠ _ from hall ⟨n,hn⟩)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
        (Submodule.finrank_lt_finrank_of_lt lt))
  have hu := (low (m+1) le_rfl).trans (Submodule.finrank_le _)
  simp at hu

def axisMap (i : Fin m) (a b : ℕ) : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ) where
  toFun v l := (if l = i then (a : ℚ) else b) * v l
  map_add' v w := by ext; simp [mul_add]
  map_smul' c v := by ext; simp [mul_left_comm]

theorem axisMap_rat (i : Fin m) (a b : ℕ) (w : Fin m → ℤ) :
    axisMap i a b (rat w) = rat (change i a b w) := by
  ext l
  by_cases h : l = i <;> simp [axisMap,rat,change,h]

theorem kernel_move (r : ℕ) {a b : ℕ}
    (hxy : x i * b = y i * a) (ho : ∀ l, l ≠ i → x l = y l)
    (w : Fin m → ℤ) (he : (∑ l, (x l : ℤ)^r * w l) = 0) :
    (∑ l, (y l : ℤ)^r * change i (a^r) (b^r) w l) = 0 := by
  have h : (x i : ℤ) * b = (y i : ℤ) * a := by exact_mod_cast hxy
  calc
    _ = (b : ℤ)^r * (∑ l, (x l : ℤ)^r * w l) := by
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      by_cases hl : l = i
      · subst l
        simp only [change,ite_true,Nat.cast_pow]
        rw [← mul_assoc,← mul_pow,← h,mul_pow]
        ring
      · simp [change,hl,ho l hl]; ring
    _ = 0 := by rw [he,mul_zero]

theorem move (r : ℕ) {a b : ℕ} (ha : (a : ℝ) ≤ T) (hb : (b : ℝ) ≤ T)
    (hxy : x i * b = y i * a) (ho : ∀ l, l ≠ i → x l = y l)
    (hs : stable r B D T y j)
    {v : Fin m → ℚ} (hv : v ∈ flag r B D T x j) :
    axisMap i (a^r) (b^r) v ∈ flag r B D T y j := by
  rw [show flag r B D T y j = _ from hs]
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w,rfl,he,hw⟩ := hv
    rw [axisMap_rat]
    refine Submodule.subset_span ⟨_,rfl,kernel_move r hxy ho w he,fun l => ?_⟩
    have hh (c : ℕ) (hc : (c : ℝ) ≤ T) :
        |((((c^r : ℕ) : ℤ) * w l : ℤ) : ℝ)| ≤
          (B l : ℝ) * (D * (T^r)^(j+1)) := by
      rw [Int.cast_mul,Int.cast_natCast,Nat.cast_pow,abs_mul,abs_of_nonneg (by positivity)]
      calc
        _ ≤ T^r * ((B l : ℝ) * (D * (T^r)^j)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hc _) (hw l) (abs_nonneg _)
            (by have := ha.trans' (Nat.cast_nonneg (α := ℝ) a); positivity)
        _ = _ := by rw [pow_succ]; ring
    by_cases hl : l = i
    · simpa only [change,ite_eq_left hl] using hh a ha
    · simpa only [change,ite_eq_right hl] using hh b hb
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c v _ hv => rw [map_smul]; exact Submodule.smul_mem _ _ hv


theorem move_change (r : ℕ) {a b h g : ℕ} {w : Fin m → ℤ}
    (ha : (a : ℝ) ≤ T) (hb : (b : ℝ) ≤ T)
    (hxy : x i * b = y i * a) (ho : ∀ l, l ≠ i → x l = y l)
    (hs : stable r B D T y j)
    (hv : rat (change i (h^r) (g^r) w) ∈ flag r B D T x j) :
    rat (change i ((a*h)^r) ((b*g)^r) w) ∈ flag r B D T y j := by
  have hm := move r ha hb hxy ho hs hv
  rw [axisMap_rat] at hm
  have eq : change i (a^r) (b^r) (change i (h^r) (g^r) w) =
      change i ((a*h)^r) ((b*g)^r) w := by
    ext u
    by_cases hu : u = i <;> simp [change,hu,mul_pow,mul_assoc]
  rwa [eq] at hm

theorem final_bound (hB : ∀ l, 1 ≤ B l) (hD : 1 ≤ D) (hT : 1 ≤ T)
    {a b : ℕ} {w : Fin m → ℤ} (hx : 0 < x i)
    (hc : b.Coprime a) (hc' : b.Coprime (w i).natAbs)
    (hj : j ≤ m) (hv : rat (change i (a^r) (b^r) w) ∈ flag r B D T x j) :
    (b : ℝ)^r * ((B i : ℝ)*(D*(T^r)^m)) ≤
    (m.factorial : ℝ) * (∏ u, ((B u:ℝ) * (D * (T^r)^m))) := by
  let R := fun l => (B l : ℝ) * (D * (T^r)^m)
  have hR (l) : 1 ≤ R l := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hB l) (one_le_mul_of_one_le_of_one_le hD
      (one_le_pow₀ (one_le_pow₀ hT)))
  have hG : ∀ v ∈ gen r B (D * (T^r)^m) x, bounded R v := by
    rintro v ⟨z,hz,_,hb⟩
    exact ⟨z,hz,hb⟩
  have result := transport_bound hR hG (axis_not_mem hx)
    (((hc.pow_right r).mul_right hc').pow_left r)
    (flag_mono hD hT r B x hj hv)
  rw [Nat.cast_pow] at result
  exact result
end JSP269.ShortFlag


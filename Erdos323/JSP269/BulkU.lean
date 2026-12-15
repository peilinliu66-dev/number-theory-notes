/-
Uniform large exponents from the ultrafield criterion.
The height scale is k log P, but the radical exposure per marked
coordinate costs only log P. Thus this proof uses k tending to infinity
while the arity stays fixed.
-/
import JSP269.FiniteU
import JSP269.Targets
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int

noncomputable section
open Filter Real Module
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open scoped Classical
namespace JSP269.Scale

variable {u : Ultrafilter ℕ} {k P : ℕ → ℕ} {m : ℕ}

def charge (P k : ℕ → ℕ) (j : ℕ) : ℝ := k j * log (P j)

def bulk (P : ℕ) (x : Fin m → ℕ) : Prop :=
  (∀ i, 1 ≤ x i ∧ x i ≤ P) ∧
  (∀ i j, i ≠ j → log P ≤ 4 * height ((x i : ℚ) / x j))

lemma charge_top (hP : Tendsto P u atTop) (hk : Tendsto k u atTop) :
    Tendsto (charge P k) u atTop := by
  have h₁ := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hP)
  refine tendsto_atTop_mono' _ ?_ h₁
  filter_upwards [hP.eventually (eventually_ge_atTop 1),hk.eventually (eventually_ge_atTop 1)]
    with j hj hj'
  have hp : (1:ℝ) ≤ P j := by exact_mod_cast hj
  have hp' : (1:ℝ) ≤ k j := by exact_mod_cast hj'
  exact le_mul_of_one_le_left (log_nonneg hp) hp'

def seqPow (u : Ultrafilter ℕ) (k a : ℕ → ℕ) : U u :=
  Ultrafield.mk (fun i => (a i : ℚ) ^ k i)

lemma lifted_input (hP : Tendsto P u atTop) (hk : Tendsto k u atTop)
    (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i ∧ a i ≤ P i) :
    seqPow u k a ≠ 0 ∧ seqPow u k a ∈ Ultrafield.bddHeight (charge_top hP hk)
       ∧ Cheap (charge P k) (seqPow u k a) := by
  unfold seqPow
  rw [Ultrafield.mk_ne_zero,Ultrafield.mk_mem_bddHeight,cheap_mk]
  refine ⟨.of_forall (fun i => ?_),⟨1,.of_forall (fun i => ?_)⟩,?_⟩
  · have hi : 0 < a i := (ha i).1
    positivity
  · have hi : (1:ℝ) ≤ a i := by exact_mod_cast (ha i).1
    rw [height_pow,←Int.cast_natCast (R := ℚ) (a i),height_intCast,Int.norm_natCast,max_eq_right hi,one_mul]
    exact mul_le_mul_of_nonneg_left (log_le_log (by linarith) (Nat.cast_le.mpr (ha i).2))
      (by positivity)
  intro ε he
  have ht : Tendsto (fun i => (k i : ℝ)) u atTop := tendsto_natCast_atTop_atTop.comp hk
  filter_upwards [ht.eventually (eventually_ge_atTop (1/ε))] with i hi
  refine ⟨a i,(ha i).1,?_,?_⟩
  · have ha' : (1:ℝ) ≤ a i := by exact_mod_cast (ha i).1
    have hi' : (1:ℝ) ≤ ε * k i := (div_le_iff₀' he).mp hi
    unfold charge
    rw [← mul_assoc]
    refine (le_mul_of_one_le_left (log_nonneg ha') hi').trans ?_
    exact mul_le_mul_of_nonneg_left (log_le_log (by linarith) (Nat.cast_le.mpr (ha i).2))
      (by positivity)
  · intro w hw
    simp [map_pow,hw]

lemma far_input (hP : Tendsto P u atTop) (hk : Tendsto k u atTop)
    (a b : ℕ → ℕ) (h : ∀ i,log (P i) ≤ 4 * height ((a i : ℚ) / b i)) :
    ¬ Tiny (charge P k) (seqPow u k a / seqPow u k b) := by
  unfold seqPow
  rw [←Ultrafield.mk_div,tiny_mk]
  intro h'
  obtain ⟨i,hi,hi'⟩ := ((h' (1/8) (by norm_num)).and
    ((charge_top hP hk).eventually (eventually_gt_atTop 0))).exists
  change height ((a i:ℚ)^k i/(b i:ℚ)^k i) ≤ _ at hi
  rw [←div_pow,height_pow] at hi
  unfold charge at hi hi'
  nlinarith [mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg (α := ℝ) (k i))]

theorem uniform_match (jac : BoundedDegreeJacobianBound) (m : ℕ) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ P ≥ N, ∀ x y : Fin m → ℕ,
      bulk P x → bulk P y → value k x = value k y → ∀ i, ∃ j, x i = y j := by
  by_contra! h
  choose k hk P hP x y hx hy he l hl using h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hp : Tendsto P u atTop := (tendsto_atTop_mono hP tendsto_id).mono_left (Ultrafilter.of_le _)
  have ht : Tendsto k u atTop := (tendsto_atTop_mono hk tendsto_id).mono_left (Ultrafilter.of_le _)
  let a (i : Fin m) (r : ℕ) := x r i
  let b (i : Fin m) (r : ℕ) := y r i
  let A i := seqPow u k (a i)
  let B i := seqPow u k (b i)
  have he' : ∑ i, A i = ∑ i, B i := by
    unfold A B seqPow
    rw [←map_sum,←map_sum]
    congr 1
    funext r
    simp only [Finset.sum_apply]
    have hh := he r
    unfold value at hh
    exact_mod_cast hh
  have hall (i) : ∃ j, A i = B j :=
    matchU jac (charge_top hp ht) A B
    (fun i => lifted_input hp ht (a i) (fun r => (hx r).1 _))
    (fun i => lifted_input hp ht (b i) (fun r => (hy r).1 _))
    he' (fun i j hij => ⟨far_input hp ht _ _ (fun r => (hx r).2 i j hij),
      far_input hp ht _ _ (fun r => (hy r).2 i j hij)⟩) i
  choose j hj using hall
  have ev (i) : ∀ᶠ r in u, a i r = b (j i) r := by
    filter_upwards [Ultrafield.mk_eq_mk.mp (hj i),ht.eventually (eventually_gt_atTop 0)] with r h₁ h₂
    exact Nat.pow_left_injective (by omega : k r ≠ 0) (by exact_mod_cast h₁)
  obtain ⟨r,hr⟩ := (eventually_all.mpr ev).exists
  exact hl r (j (l r)) (hr (l r))

end JSP269.Scale

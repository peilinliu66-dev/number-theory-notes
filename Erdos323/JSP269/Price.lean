/-
Primitive minors convert the arithmetic logarithmic-Jacobian bound to
a constraint on the actual weighted integer kernel. The comparison is
made independently at each place. All entries are actual specializations.
-/
import JSP269.Volume
import JSP269.RadPrice
import OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerProbes

noncomputable section
open Module Matrix Finset Real
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open JSP269.Scale
open scoped Classical

namespace JSP269.Vertical
variable {I J : Type} [Fintype I] [DecidableEq I]

lemma unit_at (w : FinPlace ℚ) (z : ℤ) (hz : ¬ (w.resPrime.val : ℤ) ∣ z) :
    w.abv (z : ℚ) = 1 := by
  have h := (w.abv_eq_one_iff (z : NumberField.RingOfIntegers ℚ)).mpr
    (fun h => hz ((w.intCast_mem z).mp h))
  simpa using h

def bill (x : J → ℕ) (e : I → J) : ℕ := ∏ i, x (e i)

omit [DecidableEq I] in
lemma bill_pos {x : J → ℕ} (hx : ∀ j, 0 < x j) (e : I → J) :
    0 < bill x e := prod_pos (fun _ _ => hx _)

omit [DecidableEq I] in
lemma bill_price {x : J → ℕ} (hx : ∀ j, 0 < x j) (e : I → J)
    (v : Place ℚ) :
    0 ≤ penalty v (fun i => (x (e i) : ℚ)) ∧
    penalty v (fun i => (x (e i) : ℚ)) ≤
     Gauge.arch v (log (bill x e)) - log (v.abv (bill x e : ℚ)) := by
  refine penalty_window _ (bill_pos hx e) (fun i => ?_) v
  exact covers_of_dvd (M := bill x e) (A := x (e i)) (fun _ h => h)
    (Finset.dvd_prod_of_mem (f := fun l => x (e l)) (mem_univ i))

def chart (M : Matrix I J ℚ) (x : J → ℕ) (e : I → J) (v : Place ℚ) : ℝ :=
  log (v.abv (minor M e / (bill x e : ℚ))) - penalty v (fun i => (x (e i) : ℚ))

lemma chart_light (M : Matrix I J ℚ) {x : J → ℕ} (hx : ∀ j, 0 < x j)
    (e : I → J) : Gauge.Light (chart M x e) := by
  have h := (Gauge.hasMean_arch (P := Place ℚ) (log (bill x e))).sub
    (Gauge.hasMean_log (bill x e : ℚ))
  have hp : Gauge.Light (fun v : Place ℚ => penalty v (fun i => (x (e i) : ℚ))) :=
    Gauge.light_squeeze Gauge.light_zero h.light
      (fun v => (bill_price hx e v).1) (fun v => (bill_price hx e v).2)
  exact ((Gauge.hasMean_log _).sub hp.hasMean).light

lemma chart_lift (M : Matrix I J ℚ) {x : J → ℕ} (hx : ∀ j, 0 < x j)
    (e : I → J) (v : Place ℚ) (u : ℚ) (hu : u ≠ 0)
    (z : ℤ) (hz : z ≠ 0) (hez : (z:ℚ) = u * minor M e) :
    (log (v.abv (z : ℚ)) - Gauge.arch v (log (bill x e))) - log (v.abv u) ≤
      chart M x e v := by
  have hn : minor M e ≠ 0 := right_ne_zero_of_mul (hez ▸ Int.cast_ne_zero.mpr hz :
    u * minor M e ≠ 0)
  have hb : (bill x e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (bill_pos hx e).ne'
  unfold chart
  rw [hez, map_mul,map_div₀,log_mul (v.abv.pos hu).ne' (v.abv.pos hn).ne',
    log_div (v.abv.pos hn).ne' (v.abv.pos hb).ne']
  linarith [(bill_price hx e v).2]

variable [Fintype J]

theorem weighted_price (M : Matrix I J ℚ) (e₀ : I → J) (he₀ : minor M e₀ ≠ 0)
    {x : J → ℕ} (hx : ∀ j, 0 < x j)
    (B : J → ℝ) (hB : ∀ j, 0 < B j)
    (N : ℝ) (hN : 0 < N)
    (hbill : ∀ e : I → J, minor M e ≠ 0 → (bill x e : ℝ) ≤ N * ∏ i, B (e i))
    (C : ℝ) (hC : 0 < C)
    (hs : ∀ z : J → ℤ, (∃ a : I → ℚ, ∀ j, (z j : ℚ) = ∑ i, a i * M i j) →
      (∀ j, |(z j : ℝ)| ≤ B j * ((Fintype.card I : ℝ) * C)) → z = 0) :
    ∃ sel : Place ℚ → (I → J), (∀ v, minor M (sel v) ≠ 0) ∧
    log (C ^ Fintype.card I) - log N ≤ ∑ᶠ v : Place ℚ, v.weight * chart M x (sel v) v := by
  obtain ⟨V,u,hu,hv,hm,hp⟩ := saturated M e₀ he₀
  have hiff (g : I → J) : minor V g ≠ 0 ↔ minor M g ≠ 0 := by
    rw [← Int.cast_ne_zero (α := ℚ),hm,mul_ne_zero_iff,and_iff_right hu]
  have hl (c : I → ℤ)
      (hc : ∀ j, |((c ᵥ* V) j : ℝ)| ≤ B j * ((Fintype.card I : ℝ) * C)) :
      c ᵥ* V = 0 := by
    apply hs _ _ hc
    obtain ⟨A,hA⟩ := hv.matrix
    let b : I → ℚ := fun i => c i
    refine ⟨b ᵥ* A,fun j => ?_⟩
    change _ = ((b ᵥ* A) ᵥ* M) j
    rw [Matrix.vecMul_vecMul,← hA]
    simp [b,Matrix.vecMul,dotProduct]
  obtain ⟨g,hg⟩ := volume B hB V ⟨e₀,(hiff _).mpr he₀⟩ C hC hl
  have h₁ : 0 < ∏ i, B (g i) := prod_pos (fun _ _ => hB _)
  have h₂ : 0 < C ^ Fintype.card I := pow_pos hC _
  have h₃ := abs_pos.mp ((mul_pos h₂ h₁).trans_le hg)
  have hg' : minor V g ≠ 0 := Int.cast_ne_zero.mp h₃
  have hg'' : minor M g ≠ 0 := (hiff _).mp hg'
  let cost := log (C ^ Fintype.card I) - log N
  have hpoint (v : Place ℚ) : ∃ e : I → J, minor M e ≠ 0 ∧
      Gauge.arch v cost - log (v.abv u) ≤ chart M x e v := by
    cases v with
    | fin w =>
      obtain ⟨e,he⟩ := hp _ w.resPrime.property
      have hne : minor V e ≠ 0 := fun h => he (h ▸ dvd_zero _)
      refine ⟨e,(hiff _).mp hne,?_⟩
      simpa [Gauge.arch,unit_at w _ he] using chart_lift M hx e (.fin w) u hu _ hne (hm e)
    | inf w =>
      refine ⟨g,hg'',?_⟩
      apply le_trans _ (chart_lift M hx g (.inf w) u hu _ hg' (hm g))
      refine sub_le_sub ?_ le_rfl
      have he : w.val ((minor V g : ℤ) : ℚ) = |((minor V g : ℤ) : ℝ)| := by
        have hn : w.val ((minor V g).natAbs : ℚ) = ((minor V g).natAbs:ℝ) :=
          w.map_natCast _
        rw [Nat.cast_natAbs (α := ℝ), Int.cast_abs] at hn
        rcases abs_choice ((minor V g : ℤ) : ℚ) with hp' | hp'
        · rw [Nat.cast_natAbs (α := ℚ), Int.cast_abs,hp'] at hn; exact hn
        · rw [Nat.cast_natAbs (α := ℚ), Int.cast_abs,hp',w.val.map_neg] at hn; exact hn
      have h₄ := log_le_log (mul_pos h₂ h₁) hg
      have h₅ := log_le_log (Nat.cast_pos.mpr (bill_pos hx g)) (hbill g hg'')
      rw [log_mul h₂.ne' h₁.ne'] at h₄
      rw [log_mul hN.ne' h₁.ne'] at h₅
      simp only [Gauge.arch,Gauge.isArch_place,Place.isInf_inf,ite_true,Place.abv_inf,
        he,cost]
      linarith
  choose f hne hf using hpoint
  refine ⟨f,hne,?_⟩
  have hlit := Jacobian.JetObstruction.light_select (f := chart M x) (chart_light M hx) f
  have h0 := (Gauge.hasMean_arch (P := Place ℚ) cost).sub (Gauge.hasMean_log u)
  rw [sub_zero] at h0
  exact h0.le hlit.hasMean hf

end JSP269.Vertical

/-
Short flags, §1. Integral determinant control by one distinguished unit
column. The estimate does not require a saturated lattice basis or a
separate primitive-gcd sieve in the case of codimension one.
-/
import JSP269.SieveSpec
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace JSP269.ShortFlag
variable {m : ℕ}

/-- Integer coordinates of an actual column, viewed over the fraction field. -/
def rat (z : Fin m → ℤ) : Fin m → ℚ := fun i => z i

def bounded (R : Fin m → ℝ) (v : Fin m → ℚ) : Prop :=
  ∃ z : Fin m → ℤ, rat z = v ∧ ∀ i, |(z i : ℝ)| ≤ R i

/-- Extend short generators to an integral square matrix; keep the active
axis itself as a marked column. The corresponding Cramer linear functional
kills the whole original span, including when its rank is m-1. -/
theorem square {G : Set (Fin m → ℚ)} {R : Fin m → ℝ} {i : Fin m}
    (hR : ∀ u, 1 ≤ R u) (hG : ∀ v ∈ G, bounded R v)
    (hi : Pi.single i (1 : ℚ) ∉ Submodule.span ℚ G) :
    ∃ (A : Matrix (Fin m) (Fin m) ℤ) (j : Fin m),
      A.det ≠ 0 ∧ (∀ u t, |(A u t : ℝ)| ≤ R u) ∧
      (fun u => A u j) = Pi.single i 1 ∧
      ∀ w : Fin m → ℤ, rat w ∈ Submodule.span ℚ G → A.cramer w j = 0 := by
  let S := {v : Fin m → ℚ | bounded R v}
  let e := Pi.basisFun ℚ (Fin m)
  have he (l : Fin m) : e l ∈ S := by
    refine ⟨Pi.single l 1, ?_, ?_⟩
    · ext u
      simp [e, rat, Pi.single_apply, apply_ite]
    · intro u
      by_cases hu : u = l
      · simpa [Pi.single_apply, hu] using hR l
      · simpa [Pi.single_apply, hu] using le_trans zero_le_one (hR u)
  have spanS : ⊤ ≤ Submodule.span ℚ S := by
    rw [← e.span_eq]
    exact Submodule.span_mono (Set.range_subset_iff.mpr he)
  obtain ⟨T,hT,hsp,hli⟩ := exists_linearIndependent ℚ G
  have hli' : LinearIndepOn ℚ id T := hli
  have hl : LinearIndepOn ℚ id (insert (e i) T) :=
    hli'.insert (by simpa [e,hsp] using hi)
  have ht : insert (e i) T ⊆ S := Set.insert_subset (he i) fun v hv => hG v (hT hv)
  let b' := Basis.extendLe hl ht spanS
  let b := b'.reindex (b'.indexEquiv e)
  have hb : Set.range b ⊆ S := by
    rw [show Set.range b = Set.range b' from Basis.range_reindex _ _]
    exact Basis.extendLe_subset hl ht spanS
  have hb' : insert (e i) T ⊆ Set.range b := by
    rw [show Set.range b = Set.range b' from Basis.range_reindex _ _]
    exact Basis.subset_extendLe hl ht spanS
  choose z hz hr using fun l => show bounded R (b l) from hb (Set.mem_range_self l)
  let A : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun u l => z l u
  let B : Matrix (Fin m) (Fin m) ℚ := e.toMatrix b
  have hB (u t : Fin m) : B u t = b t u := Pi.basisFun_repr ℚ (Fin m) (b t) u
  have cast : A.map (fun x => (x : ℚ)) = B := by
    ext u t
    exact (congrFun (hz t) u).trans (hB u t).symm
  obtain ⟨j,hj⟩ := hb' (Set.mem_insert (e i) T)
  refine ⟨A,j,?_,fun u t => hr t u,?_,?_⟩
  · have hh : (A.det : ℚ) ≠ 0 := by
      rw [Int.cast_det,cast]
      exact (e.isUnit_det b).ne_zero
    exact_mod_cast hh
  · ext u
    have hh := congrFun ((hz j).trans hj) u
    change (A u j : ℚ) = e i u at hh
    rw [show e i = _ from Pi.basisFun_apply _ _ _, Pi.single_apply] at hh
    simp only [Pi.single_apply]
    exact_mod_cast hh
  · intro w hw
    rw [← hsp] at hw
    have vanish : ∀ y ∈ Submodule.span ℚ T, B.cramer y j = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨t,htv⟩ := hb' (Set.mem_insert_of_mem _ hv)
        have htj : t ≠ j := by
          rintro rfl
          have hc : e i ∈ Submodule.span ℚ G :=
            Submodule.subset_span (hT (show e i ∈ T by rwa [← hj,htv]))
          exact hi (by simpa [e] using hc)
        have eq : v = (fun u => B u t) := by ext u; rw [hB,htv]
        rw [eq, cramer_apply]
        exact Matrix.det_updateCol_eq_zero htj
      | zero => simp
      | add a b _ _ ha hb => simp [ha,hb]
      | smul a v _ hv => simp [hv]
    have hh : (A.cramer w j : ℚ) = 0 := by
      rw [cramer_apply, Int.cast_det, Matrix.map_updateCol, cast]
      exact vanish (rat w) hw
    exact_mod_cast hh

theorem det_bound {R : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℤ} {i j : Fin m}
    (hR : ∀ u, 1 ≤ R u) (hA : ∀ u t, |(A u t : ℝ)| ≤ R u)
    (hj : (fun u => A u j) = Pi.single i 1) :
    |(A.det : ℝ)| * R i ≤ m.factorial * (∏ u, R u) := by
  have hr (u : Fin m) : 0 ≤ R u := le_trans zero_le_one (hR u)
  have hh (σ : Equiv.Perm (Fin m)) :
      |∏ u, (A (σ u) u : ℝ)| * R i ≤ ∏ u, R u := by
    have hp := prod_le_prod₀ (s := univ.erase j)
      (fun t _ => abs_nonneg (A (σ t) t : ℝ)) (fun t _ => hA (σ t) t)
    have hji : A (σ j) j = if σ j = i then 1 else 0 :=
      (congrFun hj (σ j)).trans (Pi.single_apply _ _ _)
    rw [abs_prod, ← prod_erase_mul univ _ (mem_univ j)]
    rw [← Equiv.prod_comp σ R, ← prod_erase_mul univ (fun t => R (σ t)) (mem_univ j)]
    by_cases hσ : σ j = i
    · rw [hji,ite_eq_left hσ,Int.cast_one,abs_one,mul_one,hσ]
      exact mul_le_mul_of_nonneg_right hp (hr i)
    · rw [hji,ite_eq_right hσ,Int.cast_zero,abs_zero,mul_zero,zero_mul]
      exact mul_nonneg (prod_nonneg fun t _ => hr (σ t)) (hr _)
  rw [Int.cast_det, Matrix.det_apply']
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hr i)).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), ∏ u, R u := by
      refine sum_le_sum fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;>
        simpa [h] using hh σ
    _ = _ := by simp [Fintype.card_perm]

/-- The distinguished coordinate is multiplied by h; all others by g. -/
def change (i : Fin m) (h g : ℕ) (w : Fin m → ℤ) : Fin m → ℤ :=
  fun l => if l = i then h * w l else g * w l

theorem cramer_dvd {A : Matrix (Fin m) (Fin m) ℤ} {i j : Fin m}
    (hj : (fun u => A u j) = Pi.single i 1)
    {h g : ℕ} {w : Fin m → ℤ} (h0 : A.cramer (change i h g w) j = 0)
    (hc : g.Coprime (h * (w i).natAbs)) : g ∣ A.det.natAbs := by
  have eq : change i h g w =
      (g : ℤ) • w + ((h : ℤ) * w i - (g : ℤ) * w i) • (fun u => A u j) := by
    rw [hj]
    ext u
    by_cases hu : u = i <;> simp [change,hu]
  rw [eq, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, cramer_apply A (fun u => A u j), updateCol_eq_self] at h0
  have dvd : (g : ℤ) ∣ ((h : ℤ) * w i) * A.det := by
    refine ⟨w i * A.det - A.cramer w j, ?_⟩
    linear_combination h0
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast] at dvd
  exact hc.dvd_of_dvd_mul_left dvd

theorem transport_bound {G : Set (Fin m → ℚ)} {R : Fin m → ℝ} {i : Fin m}
    (hR : ∀ u, 1 ≤ R u) (hG : ∀ v ∈ G, bounded R v)
    (hi : Pi.single i (1 : ℚ) ∉ Submodule.span ℚ G)
    {h g : ℕ} {w : Fin m → ℤ} (hc : g.Coprime (h * (w i).natAbs))
    (hm : rat (change i h g w) ∈ Submodule.span ℚ G) :
    (g : ℝ) * R i ≤ m.factorial * (∏ u, R u) := by
  obtain ⟨A,j,ha,he,hj,hker⟩ := square hR hG hi
  have dvd := cramer_dvd hj (hker _ hm) hc
  have gle : (g : ℝ) ≤ |(A.det : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr ha) dvd
  exact (mul_le_mul_of_nonneg_right gle (le_trans zero_le_one (hR i))).trans
    (det_bound hR he hj)

end JSP269.ShortFlag


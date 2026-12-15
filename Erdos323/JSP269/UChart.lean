/-
All minors specialize simultaneously, including the zero minors.
The rows are the coefficients of genuine absolute differentials.
-/
import JSP269.Price
import JSP269.BulkU

noncomputable section
open Module Matrix Finset Real Filter KaehlerDifferential
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open JSP269.Scale
open scoped Classical

namespace JSP269.Vertical
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {K : Type} [Field K] [CharZero K]

def fieldRows (b : Basis I K Ω[K⁄ℚ]) (g : J → K) : Matrix I J K :=
  Matrix.of fun i j => b.coord i (D ℚ K (g j))

lemma field_minor (b : Basis I K Ω[K⁄ℚ]) (g : J → K) (e : I → J) :
    minor (fieldRows b g) e = (∏ i, g (e i)) * b.det (fun i => dlog ℚ (g (e i))) := by
  change b.det (fun i => D ℚ K (g (e i))) = _
  simp_rw [← self_smul_dlog]
  rw [b.det.map_smul_univ,smul_eq_mul]

def evRows (φ : K →+* U u) (M : Matrix I J K) (n : ℕ) : Matrix I J ℚ :=
  Matrix.of fun i j => evalK φ (M i j) n

omit [CharZero K] in
lemma ev_minor (φ : K →+* U u) (M : Matrix I J K) (e : I → J) :
    (Ultrafield.mk (fun n => minor (evRows φ M n) e) : U u) = φ (minor M e) := by
  let V : Matrix I I (ℕ → ℚ) := Matrix.of fun i j => evalK φ (M i (e j))
  have hv : (fun n => minor (evRows φ M n) e) = V.det := by
    funext n
    exact ((Pi.evalRingHom (fun _ : ℕ => ℚ) n).map_det V).symm
  rw [hv,RingHom.map_det,minor,φ.map_det]
  congr 1
  ext i j
  exact Ultrafield.mk_rep (φ (M i (e j)))

omit [DecidableEq I] [CharZero K] in
lemma ev_bill (φ : K →+* U u) (g : J → K) (x : ℕ → J → ℕ)
    (h : ∀ j, (Ultrafield.mk (fun n => (x n j : ℚ)) : U u) = φ (g j)) (e : I → J) :
    (Ultrafield.mk (fun n => (bill (x n) e : ℚ)) : U u) = φ (∏ i, g (e i)) := by
  have hb : (fun n => (bill (x n) e : ℚ)) = ∏ i, (fun n => (x n (e i):ℚ)) := by
    funext n
    simp [bill,Finset.prod_apply]
  rw [hb,map_prod,map_prod]
  exact prod_congr rfl (fun i _ => h (e i))

lemma ev_chart (φ : K →+* U u) (b : Basis I K Ω[K⁄ℚ]) (g : J → K)
    (hg : ∀ j, g j ≠ 0) (x : ℕ → J → ℕ)
    (h : ∀ j, (Ultrafield.mk (fun n => (x n j : ℚ)) : U u) = φ (g j)) (e : I → J) :
    ∀ᶠ n in u, (minor (evRows φ (fieldRows b g) n) e ≠ 0 ↔ minor (fieldRows b g) e ≠ 0) ∧
    minor (evRows φ (fieldRows b g) n) e / (bill (x n) e : ℚ) =
      evalK φ (b.det (fun i => dlog ℚ (g (e i)))) n := by
  have h₁ := ev_minor φ (fieldRows b g) e
  have h₂ : ∀ᶠ n in u, minor (evRows φ (fieldRows b g) n) e ≠ 0 ↔ minor (fieldRows b g) e ≠ 0 := by
    by_cases h₃ : minor (fieldRows b g) e = 0
    · rw [h₃,map_zero] at h₁
      filter_upwards [Ultrafield.mk_eq_zero.mp h₁] with i hi
      simp [hi,h₃]
    · have h₄ := h₁.symm ▸ ((map_ne_zero_iff φ φ.injective).mpr h₃)
      filter_upwards [Ultrafield.mk_ne_zero.mp h₄] with i hi
      simp [hi,h₃]
  refine h₂.and ?_
  apply Ultrafield.mk_eq_iff.mp
  change Ultrafield.mk ((fun n => minor (evRows φ (fieldRows b g) n) e) /
    (fun n => (bill (x n) e : ℚ))) = φ (b.det (fun i => dlog ℚ (g (e i))))
  rw [Ultrafield.mk_div,h₁,ev_bill φ g x h,←map_div₀,field_minor]
  have hn : (∏ i, g (e i)) ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => hg _)
  rw [mul_div_cancel_left₀ _ hn]

end JSP269.Vertical

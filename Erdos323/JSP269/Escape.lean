/-
A fixed coordinate projection which takes arbitrarily many values
supplies as many algebraically independent samples as desired, on
one and the same arithmetic level at each step of the sequence.
-/
import JSP269.URank
import JSP269.Exceptional
import Mathlib.Data.Finsupp.Encodable

noncomputable section
open Finset Filter MvPolynomial
open OAI.NumberTheory.Vojta.Geometry
open JSP269.Scale
open scoped Classical NNRat

namespace JSP269.Vertical
variable {u : Ultrafilter ℕ} {m t : ℕ}

lemma escape_grid (q : MvPolynomial (Fin t) ℚ) (hq : q ≠ 0)
    (S : Finset (Fin m → ℕ)) (j : Fin m)
    (hs : q.totalDegree < (S.image (fun x => x j)).card) :
    ∃ a : Fin t → Fin m → ℕ, (∀ i, a i ∈ S) ∧ eval (fun i => (a i j:ℚ)) q ≠ 0 := by
  let A := (S.image (fun x => x j)).image (Nat.cast : ℕ → ℚ)
  have he : A.card = (S.image (fun x => x j)).card :=
    card_image_of_injective _ Nat.cast_injective
  have hx : (q.totalDegree:ℚ≥0) < A.card := by rw [he]; exact_mod_cast hs
  have hp : (0:ℚ≥0) < A.card := (Nat.cast_nonneg _).trans_lt hx
  let W := Fintype.piFinset fun _ : Fin t => A
  have h : ((W.filter (fun x => eval x q = 0)).card:ℚ≥0) / A.card ^ t < 1 :=
    (schwartz_zippel_totalDegree hq A).trans_lt ((div_lt_one hp).mpr hx)
  have hz : ∃ x ∈ W, eval x q ≠ 0 := by
    by_contra! hn
    rw [filter_true_of_mem hn,show W.card = A.card ^ t from Fintype.card_piFinset_const _ t,
      Nat.cast_pow,div_self (by positivity)] at h
    exact (lt_irrefl _ h)
  obtain ⟨x,hx,hnx⟩ := hz
  have hl (i) : ∃ y ∈ S, (y j:ℚ) = x i := by
    obtain ⟨v,hv,hv'⟩ := mem_image.mp (Fintype.mem_piFinset.mp hx i)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact ⟨y,hy,hv'⟩
  choose a ha ha' using hl
  exact ⟨a,ha,by rw [funext ha']; exact hnx⟩

def Escape (q : ℕ → MvPolynomial (Fin t) ℚ) : Prop :=
  (∀ i, q i ≠ 0) ∧
  ∀ p : MvPolynomial (Fin t) ℚ, p ≠ 0 → ∀ᶠ i in atTop, p ∣ q i

lemma escape_exists (t : ℕ) : ∃ q : ℕ → MvPolynomial (Fin t) ℚ, Escape q := by
  let : Countable (MvPolynomial (Fin t) ℚ) := by
    exact (AddMonoidAlgebra.coeff_injective (R := ℚ) (M := Fin t →₀ ℕ)).countable
  obtain ⟨f,hf⟩ := exists_surjective_nat (MvPolynomial (Fin t) ℚ)
  let s (n : ℕ) := (range n).filter fun j => f j ≠ 0
  refine ⟨fun n => ∏ j ∈ s n, f j,fun _ => prod_ne_zero_iff.mpr
    (fun j hj => (mem_filter.mp hj).2),?_⟩
  intro p hp
  obtain ⟨j,rfl⟩ := hf p
  filter_upwards [eventually_gt_atTop j] with n hn
  exact dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hn,hp⟩)

lemma escape_independent {q : ℕ → MvPolynomial (Fin t) ℚ}
    (h : Escape q) (hu : (u : Filter ℕ) ≤ atTop)
    (x : ℕ → Fin t → ℕ) (hx : ∀ n, eval (fun i => (x n i:ℚ)) (q n) ≠ 0) :
    AlgebraicIndependent ℚ (fun i => uq u (fun n => x n i)) := by
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hn
  let y : Fin t → ℕ → ℚ := fun i n => x n i
  let φ : (ℕ → ℚ) →ₐ[ℚ] U u := Ultrafield.mk.toRatAlgHom
  have he : φ (aeval y p) = 0 := by
    rw [comp_aeval_apply]
    exact hp
  have he' := Ultrafield.mk_eq_zero.mp he
  obtain ⟨n,hn',hd⟩ := (he'.and ((h.2 p hn).filter_mono hu)).exists
  have h₀ : eval (fun i => (x n i : ℚ)) p = 0 := by
    change Pi.evalAlgHom ℚ (fun _ : ℕ => ℚ) n (aeval y p) = 0 at hn'
    rw [comp_aeval_apply,aeval_eq_eval] at hn'
    exact hn'
  obtain ⟨r,hr⟩ := hd
  exact hx n (by rw [hr,map_mul,h₀,zero_mul])

end JSP269.Vertical

/-
JSP 269 / Erdős 323. The exceptional polynomial in the signed
level-set estimate can be arbitrary and may depend on the exponent
of the error. The quantitative hypothesis below is kept explicit.
-/
import JSP269.Targets
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

noncomputable section
open Finset MvPolynomial Filter
open scoped Classical NNRat
namespace JSP269

def rat {m : ℕ} (x : Fin m → ℕ) : Fin m → ℚ := fun i => x i

lemma many_nonzeros {m P : ℕ} {q : MvPolynomial (Fin m) ℚ}
    (hne : q ≠ 0) (hp : 2*q.totalDegree+1 ≤ P) :
    P^m ≤ 2 * ((box P m).filter (fun x => eval (rat x) q ≠ 0)).card := by
  let A := (range P).image (Nat.cast : ℕ → ℚ)
  have ha : A.card = P := by
    unfold A
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
  let Z := (box P m).filter (fun x => eval (rat x) q = 0)
  let W := (Fintype.piFinset (fun _ : Fin m => A)).filter (fun y => eval y q = 0)
  have hw : Z.card ≤ W.card := by
    apply card_le_card_of_injOn rat
    · intro z hz
      obtain ⟨h,hz⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i =>
        mem_image_of_mem _ (Fintype.mem_piFinset.mp h i)),hz⟩
    · intro x _ y _ he
      exact funext fun i => Nat.cast_injective (R:=ℚ) (congrFun he i)
  have hs := schwartz_zippel_totalDegree hne A
  rw [ha] at hs
  have hp0 : (0:ℚ≥0) < P := by exact_mod_cast (by omega : 0 < P)
  have hr : (W.card : ℚ≥0) / (P:ℚ≥0)^m ≤ 1 / 2 := hs.trans (by
    rw [div_le_div_iff₀ hp0 (by positivity),one_mul,mul_comm]
    exact_mod_cast (by omega : 2*q.totalDegree ≤ P))
  have hw' : 2*W.card ≤ P^m := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at hr
    exact_mod_cast hr
  have hZ := card_filter_add_card_filter_not (s := box P m) (fun x => eval (rat x) q = 0)
  rw [box_card] at hZ
  change Z.card + ((box P m).filter (fun x => eval (rat x) q ≠ 0)).card = P^m at hZ
  omega

def good {r : ℕ} (q : MvPolynomial (Fin (r+2)) ℚ) (z : (Fin (r+1) → ℕ) × ℕ) : Prop :=
  eval (Fin.cons (z.2:ℚ) (rat z.1) : Fin (r+2) → ℚ) q ≠ 0

/-- Specialization to the one sign pattern required from Lemma 4.1 of
Davidson and Wooley, after taking d large and absorbing the constant. -/
def OffPolynomial (r : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ q : MvPolynomial (Fin (r+2)) ℚ, q ≠ 0 ∧
    ∀ᶠ P : ℕ in atTop, ∀ b t : ℕ, t ∈ range P →
      ((((box P (r+1)) ×ˢ range P).filter fun z =>
        t^(r+2) + value (r+2) z.1 = z.2^(r+2) + b ∧ good q z).card : ℝ) ≤ (P:ℝ)^δ

theorem signed_of_offPolynomial {r : ℕ} (h : OffPolynomial r) : SignedEstimate r := by
  intro δ hδ
  obtain ⟨q,hq,hu⟩ := h δ hδ
  let p := finSuccEquiv ℚ (r+1) q
  have hp : p ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv ℚ (r+1)).injective).mpr hq
  let c := p.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  refine ⟨p.natDegree,?_⟩
  filter_upwards [hu,eventually_ge_atTop (2*c.totalDegree+1)] with P hP hd
  let S := (box P (r+1)).filter (fun x => eval (rat x) c ≠ 0)
  let R := fun x : Fin (r+1) → ℕ => (range P).filter (fun y => ¬good q (x,y))
  have hr (x) (hx : x ∈ S) : (R x).card ≤ p.natDegree := by
    let g := p.map (eval (rat x))
    have hg : g ≠ 0 := by
      intro h0
      apply (mem_filter.mp hx).2
      change eval (rat x) (p.coeff p.natDegree) = 0
      rw [← Polynomial.coeff_map]
      change g.coeff p.natDegree = 0
      rw [h0, Polynomial.coeff_zero]
    apply le_trans _ (le_trans (Multiset.toFinset_card_le g.roots)
      (g.card_roots'.trans Polynomial.natDegree_map_le))
    apply card_le_card_of_injOn (Nat.cast : ℕ → ℚ)
    · intro y hy
      have hn := (mem_filter.mp hy).2
      rw [Finset.mem_coe,Multiset.mem_toFinset, Polynomial.mem_roots hg,Polynomial.IsRoot.def]
      unfold good at hn
      rw [eval_eq_eval_mv_eval'] at hn
      exact not_not.mp hn
    · exact Nat.cast_injective.injOn
  refine ⟨⌊(P:ℝ)^δ⌋₊,Nat.floor_le (by positivity),⟨{
    S := S
    inside := filter_subset _ _
    many := many_nonzeros hc hd
    R := R
    small := hr
    bound := ?_ }⟩⟩
  intro b t ht
  refine le_trans (card_le_card ?_) (Nat.le_floor (hP b t ht))
  intro z hz
  obtain ⟨hm,he,hn⟩ := mem_filter.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hx).1,hy⟩,
    he,Classical.byContradiction fun e => hn (mem_filter.mpr ⟨hy,e⟩)⟩

#print axioms JSP269.signed_of_offPolynomial
end JSP269


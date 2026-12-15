/-
An elementary lower bound on ordered coprime pairs in the positive box.
No use of zeta values: 1/d² ≤ 1/(d-1/2)-1/(d+1/2).
-/
import JSP269.Targets
noncomputable section
open Finset Real
open scoped Classical

namespace JSP269.Cut

def rect (P : ℕ) := Icc 1 P ×ˢ Icc 1 P

def prim (P : ℕ) := (rect P).filter fun z => Nat.Coprime z.1 z.2

theorem rect_card (P : ℕ) : (rect P).card = P^2 := by
  simp [rect, Nat.card_Icc,sq]

theorem rect_mem {a : ℕ × ℕ} {P : ℕ} :
    a ∈ rect P ↔ (1 ≤ a.1 ∧ a.1 ≤ P) ∧ (1 ≤ a.2 ∧ a.2 ≤ P) := by
  simp [rect]

theorem div_in_box {d x P : ℕ} (hd : 0 < d) (hx : 1 ≤ x ∧ x ≤ P)
    (h : d ∣ x) : x / d ∈ Icc 1 (P/d) := by
  exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr (by simpa using Nat.le_of_dvd hx.1 h),
    Nat.div_le_div_right hx.2⟩

lemma div_inj {d a b : ℕ} (ha : d ∣ a) (hb : d ∣ b) (he : a/d = b/d) : a = b := by
  calc
    _ = a / d * d := (Nat.div_mul_cancel ha).symm
    _ = b / d * d := by rw [he]
    _ = _ := Nat.div_mul_cancel hb

lemma reciprocal_bound (i : ℕ) :
    (1:ℝ) / ((i:ℝ)+2)^2 ≤ 2/(2*i+3) - 2/(2*(i+1)+3) := by
  have h : (0:ℝ) ≤ i := Nat.cast_nonneg _
  field_simp
  nlinarith

lemma reciprocal_sum (P : ℕ) :
    (∑ i ∈ range P, (1:ℝ) / ((i:ℝ)+2)^2) ≤ (2:ℝ)/3 - 2/(2*(P:ℝ)+3) := by
  induction P with
  | zero => norm_num
  | succ p ih =>
    rw [sum_range_succ,Nat.cast_succ]
    exact (add_le_add ih (reciprocal_bound p)).trans_eq (by ring)

lemma bad_price (P : ℕ) : (∑ i ∈ range P, (P/(i+2))^2) * 3 ≤ 2*P^2 := by
  have hs (i : ℕ) : (((P / (i+2))^2:ℕ) : ℝ) ≤ (P:ℝ)^2 * (1/((i:ℝ)+2)^2) := by
    have he : ((P / (i+2) : ℕ) : ℝ) ≤ (P:ℝ)/(i+2) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self P (i+2)
    rw [Nat.cast_pow, mul_one_div, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) he _
  have h₁ := sum_le_sum (s := range P) fun i _ => hs i
  rw [←Nat.cast_sum, ←mul_sum] at h₁
  have h₂ : (∑ i ∈ range P, (1:ℝ) / ((i:ℝ)+2)^2) ≤ 2/3 :=
    (reciprocal_sum _).trans (sub_le_self _ (by positivity))
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))
  have h₄ : ((∑ i ∈ range P, (P/(i+2))^2 : ℕ) : ℝ) * 3 ≤ 2 * (P:ℝ)^2 := by linarith
  exact_mod_cast h₄

theorem primitive_mass (P : ℕ) : P^2 ≤ 3*(prim P).card := by
  let bad := (rect P).filter fun z => ¬ Nat.Coprime z.1 z.2
  let f := fun z : ℕ × ℕ => Nat.gcd z.1 z.2 - 2
  have hg {z : ℕ × ℕ} (hz : z ∈ bad) :
      1 < Nat.gcd z.1 z.2 ∧ Nat.gcd z.1 z.2 ≤ P := by
    obtain ⟨h,hc⟩ := mem_filter.mp hz
    obtain ⟨⟨hx,hx'⟩,_⟩ := rect_mem.mp h
    have hi := Nat.gcd_pos_of_pos_left z.2 hx
    have hh : Nat.gcd z.1 z.2 ≠ 1 := hc
    exact ⟨by omega, (Nat.le_of_dvd hx (Nat.gcd_dvd_left _ _)).trans hx'⟩
  have hmap : Set.MapsTo f (bad : Set (ℕ × ℕ)) (range P : Set ℕ) := by
    intro z hz
    have := hg hz
    unfold f
    exact mem_range.mpr (by omega)
  have hb : bad.card ≤ ∑ i ∈ range P, (P/(i+2))^2 := by
    rw [card_eq_sum_card_fiberwise hmap]
    refine sum_le_sum fun i _ => ?_
    rw [←rect_card]
    have hdiv {z : ℕ × ℕ} (hz : z ∈ bad.filter (fun z => f z = i)) :
        i+2 ∣ z.1 ∧ i+2 ∣ z.2 := by
      obtain ⟨hb,he⟩ := mem_filter.mp hz
      have hi := hg hb
      unfold f at he
      rw [show i+2 = Nat.gcd z.1 z.2 by omega]
      exact ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩
    apply card_le_card_of_injOn (fun z => (z.1 / (i+2),z.2 / (i+2)))
    · intro z hz
      have h := rect_mem.mp (mem_filter.mp (mem_filter.mp hz).1).1
      exact mem_product.mpr ⟨div_in_box (by omega) h.1 (hdiv hz).1,
        div_in_box (by omega) h.2 (hdiv hz).2⟩
    · intro z hz w hw he
      exact Prod.ext (div_inj (hdiv hz).1 (hdiv hw).1 (Prod.mk.inj he).1)
        (div_inj (hdiv hz).2 (hdiv hw).2 (Prod.mk.inj he).2)
  have hc := card_filter_add_card_filter_not (s := rect P) (fun z => Nat.Coprime z.1 z.2)
  rw [rect_card] at hc
  change (prim P).card + bad.card = P^2 at hc
  have := bad_price P
  omega
#print axioms JSP269.Cut.primitive_mass
end JSP269.Cut

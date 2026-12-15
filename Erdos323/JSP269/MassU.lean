/-
Discarding small rational ratios is inexpensive. A denominator and
numerator of height below log(P)/4 each have at most P^(1/4) choices;
the remaining coordinates of the original tuple identify the ratio.
-/
import JSP269.BulkU
import JSP269.Primitive
import Mathlib.Data.Nat.Sqrt

noncomputable section
open Filter Real Module Finset
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open scoped Classical
namespace JSP269.Scale

variable {m : ℕ}

def posBox (P m : ℕ) := Fintype.piFinset (fun _ : Fin m => Icc 1 P)
def good (P m : ℕ) := (posBox P m).filter (bulk P)
def gap (P : ℕ) (a : Fin m × Fin m) :=
  (posBox P m).filter (fun x => a.1 ≠ a.2 ∧ 4 * height ((x a.1 : ℚ)/x a.2) < log P)

lemma posBox_card (P m : ℕ) : (posBox P m).card = P^m := by simp [posBox,Nat.card_Icc]

lemma pos_entry {P : ℕ} {x : Fin m → ℕ} (hx : x ∈ posBox P m) (i) :
    1 ≤ x i ∧ x i ≤ P := mem_Icc.mp (Fintype.mem_piFinset.mp hx i)

lemma small_pair (P : ℕ) (z : ℚ) (hz : 0 < z) (h : 4 * height z < log P) :
    (z.num.natAbs,z.den) ∈ Cut.rect P.sqrt.sqrt := by
  let w := max z.num.natAbs z.den
  have hw : 0 < w := z.den_pos.trans_le (le_max_right _ _)
  rw [height_eq,Module.finrank_self,Rat.logHeight₁_eq_log_max,Nat.cast_one,div_one] at h
  have ha : (w:ℝ)^4 < P := by
    apply lt_of_not_ge
    intro h'
    have hp : 0 < P := by
      by_contra! h0
      rw [show P = 0 by omega,Nat.cast_zero,Real.log_zero] at h
      exact (not_lt_of_ge (mul_nonneg (by norm_num) (log_nonneg
        (show (1:ℝ) ≤ (w:ℝ) by exact_mod_cast hw)))) h
    have hl := Real.log_le_log (Nat.cast_pos.mpr hp) h'
    rw [log_pow] at hl
    norm_num at hl
    exact not_lt_of_ge hl h
  have ha' : w ^ 4 ≤ P := by exact_mod_cast ha.le
  have he : w ≤ P.sqrt.sqrt := by rw [Nat.le_sqrt',Nat.le_sqrt',←pow_mul]; exact ha'
  exact Cut.rect_mem.mpr ⟨⟨Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hz.ne'),
    (le_max_left _ _).trans he⟩, z.den_pos,(le_max_right _ _).trans he⟩

def fill (P : ℕ) (i : Fin m) :=
   Fintype.piFinset (fun j : Fin m => if j = i then {1} else Icc 1 P)

lemma fill_card (P : ℕ) (i : Fin m) : P * (fill P i).card = P^m := by
  rw [fill,Fintype.card_piFinset]
  rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
  simp only [ite_true,card_singleton,one_mul]
  have eq := Finset.prod_congr (s₁ := (univ : Finset (Fin m)).erase i)
    (s₂ := (univ : Finset (Fin m)).erase i) (f := fun j =>
      (if j = i then ({1} : Finset ℕ) else Icc 1 P).card)
    (g := fun _ => P) (by rfl) (fun j hj => by simp [(mem_erase.mp hj).1,Nat.card_Icc])
  rw [eq,Finset.mul_prod_erase _ (fun _ => P) (mem_univ i)]
  simp

lemma gap_card (P : ℕ) (a : Fin m × Fin m) :
    P * (gap P a).card ≤ P^m * P.sqrt := by
  let q (x : Fin m → ℕ) := (x a.1 : ℚ) / x a.2
  have hq (x) (hx : x ∈ gap P a) : 0 < q x := by
    have h := pos_entry (mem_filter.mp hx).1
    exact div_pos (Nat.cast_pos.mpr (h a.1).1) (Nat.cast_pos.mpr (h a.2).1)
  have hc : (gap P a).card ≤ ((fill P a.1) ×ˢ (Cut.rect P.sqrt.sqrt)).card := by
    apply card_le_card_of_injOn
      (fun x => (Function.update x a.1 1,(q x).num.natAbs,(q x).den))
    · intro x hx
      refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun j => ?_),
        small_pair P _ (hq _ hx) (mem_filter.mp hx).2.2⟩
      by_cases h : j = a.1
      · simp [h]
      · simp [h,pos_entry (mem_filter.mp hx).1 j]
    intro x hx y hy h
    have hu := (Prod.mk.inj h).1
    have he := Prod.mk.inj (Prod.mk.inj h).2
    have hp : (q x).num = (q y).num := by
      have he' := congrArg (fun n : ℕ => (n:ℤ)) he.1
      rw [Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hq x hx).le),
        Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hq y hy).le)] at he'
      exact he'
    have hq' : q x = q y := by
      rw [←(q x).num_div_den,←(q y).num_div_den,hp,he.2]
    have ho (j) (hj : j ≠ a.1) : x j = y j := by simpa [hj] using congrFun hu j
    funext j
    by_cases hj : j = a.1
    · have hh := ho a.2 (mem_filter.mp hx).2.1.symm
      unfold q at hq'
      rw [←hh] at hq'
      have hx₂ : (x a.2:ℚ) ≠ 0 := (Nat.cast_pos.mpr (pos_entry (mem_filter.mp hx).1 a.2).1).ne'
      rw [hj]
      exact_mod_cast (div_left_inj' hx₂).mp hq'
    exact ho j hj
  rw [card_product,Cut.rect_card] at hc
  refine (Nat.mul_le_mul_left P hc).trans ?_
  rw [←mul_assoc,fill_card]
  exact Nat.mul_le_mul_left _ (Nat.sqrt_le' _)

theorem positive_mass (m P : ℕ) (hp : 1 ≤ P) (hm : (2*m^2)^2 ≤ P) :
    P^m ≤ 2*(good P m).card := by
  have hc : posBox P m ⊆ good P m ∪ univ.biUnion (gap (m := m) P) := by
    intro x hx
    by_cases h : bulk P x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    obtain ⟨i,j,hn,hh⟩ : ∃ i j, i ≠ j ∧ 4 * height ((x i : ℚ)/x j) < log P := by
      have h' : ¬∀ i j, i ≠ j → log P ≤ 4 * height ((x i : ℚ)/x j) :=
        fun hh => h ⟨pos_entry hx, hh⟩
      push Not at h'
      exact h'
    exact mem_union_right _ (mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨hx,hn,hh⟩⟩)
  have h := (card_le_card hc).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  rw [posBox_card] at h
  have hh := Nat.mul_le_mul_left P h
  rw [mul_add,mul_sum] at hh
  have h' := Finset.sum_le_sum (s := univ) (fun a _ => gap_card (m := m) P a)
  rw [Finset.sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] at h'
  have hz : 2 * (m*m * (P^m*P.sqrt)) ≤ P * P^m := by
    have hS : 2*m^2 ≤ P.sqrt := Nat.le_sqrt'.mpr hm
    have hd := (Nat.mul_le_mul_right P.sqrt hS).trans (Nat.sqrt_le P)
    calc
      _ = (2*m^2*P.sqrt) * P^m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hd
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [←mul_assoc,mul_comm P 2,mul_assoc]
  omega

end JSP269.Scale

/-
Short flags, §3. A single replacement costs at most C choices in each
integer fibre. No multiplicity or label tuple enters the estimate.
-/
import JSP269.ShortFlagAlgebra
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.PrimeFin
noncomputable section
open Finset Module
open scoped Classical
namespace JSP269.ShortFlag
variable {m r j : ℕ} {B x y : Fin m → ℕ} {D T U : ℝ} {i : Fin m}

variable {C : ℕ} {S : Finset (Fin m → ℕ)} {p : (Fin m → ℕ) → ℕ}

/-- Remove the chosen prime from one coordinate and leave all other
coordinates as they really are. -/
def bone (i : Fin m) (p : (Fin m → ℕ) → ℕ) (x : Fin m → ℕ) :=
  Function.update x i (x i / p x)

theorem bone_self (i : Fin m) (hx : p x ∣ x i) :
    bone i p x i * p x = x i := by
  rw [bone, Function.update_self, Nat.div_mul_cancel hx]

theorem bone_eq (hx : p x ∣ x i) (hy : p y ∣ y i)
    (he : bone i p x = bone i p y) :
    x i * p y = y i * p x ∧ ∀ l, l ≠ i → x l = y l := by
  constructor
  · calc
      _ = bone i p x i * p x * p y := by rw [bone_self i hx]
      _ = bone i p y i * p y * p x := by rw [he]; ring
      _ = _ := by rw [bone_self i hy]
  · intro l hl
    simpa [bone, hl] using congrFun he l

theorem image_bound (hU : 1 < U) (hS : ∀ x ∈ S, ∀ l, 0 < x l ∧ x l ≤ B l)
    (hp : ∀ x ∈ S, p x ∣ x i ∧ U ≤ (p x : ℝ)) :
    ((S.image (bone i p)).card : ℝ) * U ≤ ∏ l, (B l : ℝ) := by
  have up : 0 < U := lt_trans zero_lt_one hU
  let W := Function.update B i ⌊(B i : ℝ) / U⌋₊
  have hsub : S.image (bone i p) ⊆ Fintype.piFinset (fun l => Icc 1 (W l)) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    rw [Fintype.mem_piFinset]
    intro l
    rw [mem_Icc]
    by_cases hl : l = i
    · subst l
      obtain ⟨hd,hu⟩ := hp x hx
      have eq := bone_self i hd
      constructor
      · have pos : 0 < bone i p x i * p x := eq.symm ▸ (hS x hx i).1
        exact Nat.pos_of_mul_pos_right pos
      · rw [show W i = _ from Function.update_self ..]
        refine Nat.le_floor ((le_div_iff₀ up).mpr ?_)
        calc
          _ ≤ (bone i p x i : ℝ) * (p x : ℝ) :=
            mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
          _ = (x i : ℝ) := by exact_mod_cast eq
          _ ≤ _ := Nat.cast_le.mpr (hS x hx i).2
    · simpa [W,bone,hl] using (show 1 ≤ x l ∧ x l ≤ B l from hS x hx l)
  have hcard : (S.image (bone i p)).card ≤ ∏ l, W l := by
    simpa [Fintype.card_piFinset, Nat.card_Icc] using card_le_card hsub
  calc
    _ ≤ ((∏ l, W l : ℕ) : ℝ) * U := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) up.le
    _ ≤ _ := by
      rw [Nat.cast_prod, ← prod_erase_mul univ _ (mem_univ i),
        ← prod_erase_mul univ (fun u => (B u : ℝ)) (mem_univ i),mul_assoc]
      have eq : ∏ l ∈ univ.erase i, (W l : ℝ) = ∏ l ∈ univ.erase i, (B l : ℝ) := by
        exact prod_congr rfl fun l hl => by simp [W, (mem_erase.mp hl).1]
      rw [eq, show W i = _ from Function.update_self ..]
      exact mul_le_mul_of_nonneg_left
        ((le_div_iff₀ up).mp (Nat.floor_le (by positivity))) (by positivity)

theorem prime_count {A : Finset ℕ} {Z : ℕ} (hU : 1 < U)
    (hZ : 0 < Z) (hC : (Z : ℝ) < U^(C+1))
    (hp : ∀ a ∈ A, a.Prime ∧ a ∣ Z ∧ U ≤ (a : ℝ)) :
    A.card ≤ C := by
  have dvd := prod_primes_dvd (s := A) Z (fun a ha => (hp a ha).1.prime)
    (fun a ha => (hp a ha).2.1)
  by_contra! hc
  apply hC.not_ge
  calc
    _ ≤ U ^ A.card := pow_le_pow_right₀ hU.le hc
    _ = ∏ _a ∈ A, U := (prod_const _).symm
    _ ≤ ∏ a ∈ A, (a : ℝ) := prod_le_prod₀ (fun a _ => le_trans zero_le_one hU.le)
        (fun a ha => (hp a ha).2.2)
    _ ≤ _ := by rw [← Nat.cast_prod]; exact Nat.cast_le.mpr (Nat.le_of_dvd hZ dvd)

theorem peel (hU : 1 < U) (hS : ∀ x ∈ S, ∀ l, 0 < x l ∧ x l ≤ B l)
    (hp : ∀ x ∈ S, (p x).Prime ∧ p x ∣ x i ∧ U ≤ (p x : ℝ))
    (hbad : ∀ x ∈ S, ∃ Z : ℕ, 0 < Z ∧ (Z : ℝ) < U^(C+1) ∧
      ∀ y ∈ S, bone i p x = bone i p y → p y ∣ Z) :
    (S.card : ℝ) * U ≤ (C : ℝ) * (∏ l, (B l : ℝ)) := by
  have card : S.card ≤ C * (S.image (bone i p)).card := by
    refine card_le_mul_card_image S C ?_
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨Z,hZ,hC,hd⟩ := hbad x hx
    let T := S.filter fun y => bone i p y = bone i p x
    have inj : Set.InjOn p ↑T := by
      intro y hy z hz eq
      obtain ⟨hy',hey⟩ := mem_filter.mp hy
      obtain ⟨hz',hez⟩ := mem_filter.mp hz
      have same := hey.trans hez.symm
      have hd1 := (hp y hy').2.1
      have hd2 := (hp z hz').2.1
      ext l
      by_cases hl : l = i
      · subst l
        exact (bone_self i hd1).symm.trans (by rw [eq,same,bone_self i hd2])
      · exact (bone_eq hd1 hd2 same).2 l hl
    change T.card ≤ C
    rw [← card_image_of_injOn inj]
    apply prime_count hU hZ hC
    intro q hq
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    obtain ⟨hy',hey⟩ := mem_filter.mp hy
    exact ⟨(hp y hy').1, hd y hy' hey.symm,(hp y hy').2.2⟩
  calc
    _ ≤ ((C * (S.image (bone i p)).card : ℕ) : ℝ) * U :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (le_trans zero_le_one hU.le)
    _ ≤ _ := by
      rw [Nat.cast_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (image_bound hU hS (fun x hx => (hp x hx).2)) (by positivity)
end JSP269.ShortFlag


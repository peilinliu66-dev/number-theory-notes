/-
JSP 269 / Erdős 323. Reduction to one signed block, without a pointwise
bound on the exceptional part of the unsigned critical sum.
This file proves implications. No block estimate is assumed globally.
-/
import JSP269.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
open scoped Classical
namespace JSP269
variable {P r k B D : ℕ}

/-- The only sign pattern required is r+1 positive terms and one negative term.
The shifted right-hand side avoids subtraction of natural numbers. -/
structure Block (k P r D B : ℕ) where
  S : Finset (Fin (r+1) → ℕ)
  inside : S ⊆ box P (r+1)
  many : P^(r+1) ≤ 2 * S.card
  R : (Fin (r+1) → ℕ) → Finset ℕ
  small : ∀ x ∈ S, (R x).card ≤ D
  bound : ∀ b t : ℕ, t ∈ range P →
    ((S ×ˢ range P).filter fun z => t^k + value k z.1 = z.2^k + b ∧ z.2 ∉ R z.1).card ≤ B

def values (k P m : ℕ) := (box P m).image (value k)

namespace Block

variable (H : Block k P r D B)

def liftTuple (z : ℕ × (Fin (r+1) → ℕ)) : Fin (r+2) → ℕ :=
  Fin.cons z.1 z.2

def lifted (H : Block k P r D B) := (range P ×ˢ H.S).image liftTuple

theorem lifted_card : H.lifted.card = P * H.S.card := by
  unfold lifted
  rw [card_image_of_injOn, card_product,card_range]
  intro x _ y _ he
  exact Prod.ext (Fin.cons_injective2 he).1 (Fin.cons_injective2 he).2

theorem lifted_inside : H.lifted ⊆ box P (r+2) := by
  intro x hx
  obtain ⟨⟨t,y⟩,h,rfl⟩ := mem_image.mp hx
  obtain ⟨ht,hy⟩ := mem_product.mp h
  apply Fintype.mem_piFinset.mpr
  intro i
  induction i using Fin.cases with
  | zero => simpa [liftTuple] using ht
  | succ j => simpa [liftTuple] using Fintype.mem_piFinset.mp (H.inside hy) j

lemma lifted_info {x : Fin (r+2) → ℕ} (hx : x ∈ H.lifted) :
    x 0 ∈ range P ∧ (fun j : Fin (r+1) => x j.succ) ∈ H.S := by
  obtain ⟨⟨t,y⟩,h,rfl⟩ := mem_image.mp hx
  simpa [liftTuple] using mem_product.mp h

theorem lifted_bound (b : ℕ) :
    ((H.lifted ×ˢ range P).filter fun z =>
      value k z.1 = z.2^k + b ∧ z.2 ∉ H.R (fun i => z.1 i.succ)).card ≤ P * B := by
  let T := (H.lifted ×ˢ range P).filter fun z =>
      value k z.1 = z.2^k + b ∧ z.2 ∉ H.R (fun i => z.1 i.succ)
  let f := fun z : (Fin (r+2) → ℕ) × ℕ => z.1 0
  have hs : Set.MapsTo f (T : Set _) (range P : Set _) :=
    fun z hz => (H.lifted_info (mem_product.mp (mem_filter.mp hz).1).1).1
  change T.card ≤ _
  rw [card_eq_sum_card_fiberwise hs]
  refine (sum_le_sum (s := range P) (g := fun _ => B) ?_).trans (by simp)
  intro t ht
  refine le_trans ?_ (H.bound b t ht)
  apply card_le_card_of_injOn (fun z => ((fun j : Fin (r+1) => z.1 j.succ),z.2))
  · intro z hz
    obtain ⟨hz',he⟩ := mem_filter.mp hz
    obtain ⟨hz'',hv,hn⟩ := mem_filter.mp hz'
    obtain ⟨hx,hy⟩ := mem_product.mp hz''
    refine mem_filter.mpr ⟨mem_product.mpr ⟨(H.lifted_info hx).2,hy⟩,?_,hn⟩
    change z.1 0 = t at he
    rw [← he, ← hv]
    exact (Fin.sum_univ_succ (fun i => z.1 i ^ k)).symm
  · intro z hz w hw he
    have hf : z.1 0 = w.1 0 := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
    refine Prod.ext ?_ (Prod.mk.inj he).2
    funext i
    induction i using Fin.cases with
    | zero => exact hf
    | succ j => exact congrFun (Prod.mk.inj he).1 j

private theorem finish {m E : ℕ} {S : Finset (Fin (m+1) → ℕ)}
    (hS : S ⊆ box P (m+1)) (hsize : P^(m+1) ≤ 2*S.card)
    (R : (Fin (m+1) → ℕ) → Finset ℕ)
    (hs : ∀ x ∈ S, (R x).card ≤ D)
    (hb : ∀ b : ℕ,
      ((S ×ˢ range P).filter fun z => value k z.1 = z.2 ^ k + b ∧ z.2 ∉ R z.1).card ≤ E)
    {L : ℕ} (hL : E ≤ P * L) (hP : 0 < P) :
    P^(m+1) ≤ 4 * (values k P (m+1)).card * (D^(m+1) + (m+1)*L) := by
  have h := distinct_value_bound k P D E S hS R hs hb
  have hu : S.card ≤ P^(m+1) := (card_le_card hS).trans_eq (box_card ..)
  have hv : (S.image (value k)).card ≤ (values k P (m+1)).card :=
    card_le_card (image_mono (value k) hS)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hP (m+1))
  calc
    _ = (P^(m+1))^2 := (sq _).symm
    _ ≤ (2*S.card)^2 := Nat.pow_le_pow_left hsize _
    _ = 4 * S.card ^ 2 := by ring
    _ ≤ 4 * ((S.image (value k)).card * (S.card * D ^ (m+1) + (m+1) * (P^m * E))) :=
      Nat.mul_le_mul_left _ h
    _ ≤ 4 * ((values k P (m+1)).card * (P^(m+1) * D^(m+1) + (m+1) * (P^m * (P * L)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hv (Nat.add_le_add
        (Nat.mul_le_mul_right _ hu) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hL))))
    _ = _ := by ring

/-- The critical estimate loses only a factor B. -/
theorem critical (hP : 0 < P) (H : Block k P r D B) :
    P^(r+2) ≤ 4 * (values k P (r+2)).card * (D^(r+2) + (r+2)*B) := by
  apply finish H.lifted_inside _ (fun x => H.R fun j => x j.succ)
    (fun _ hx => H.small _ (H.lifted_info hx).2) H.lifted_bound le_rfl hP
  rw [H.lifted_card, pow_succ, mul_comm (P^(r+1)), mul_left_comm 2]
  exact Nat.mul_le_mul_left _ H.many

/-- No power loss for one fewer summand if B ≤ P. -/
theorem subcritical (hk : k ≠ 0) (hP : 0 < P) (H : Block k P r D B) (hb : B ≤ P) :
    P^(r+1) ≤ 4 * (values k P (r+1)).card * (D^(r+1) + (r+1)) := by
  have he := fun b => H.bound b 0 (mem_range.mpr hP)
  simp only [zero_pow hk, zero_add] at he
  simpa using finish H.inside H.many H.R H.small he (L := 1) (by simpa using hb) hP

/-- For shorter tuples a single slice of the large set has density ≥ 1/2. -/
theorem drop (P k r D B : ℕ) (hP : 0 < P)
    (H : Block k P (r+1) D B) : Nonempty (Block k P r D B) := by
  let T := fun t => (box P (r+1)).filter
    (fun x => (Fin.cons t x : Fin (r+2) → ℕ) ∈ H.S)
  have maps : Set.MapsTo (fun x : Fin (r+2) → ℕ => x 0)
      (H.S : Set _) (range P : Set ℕ) := fun x hx => Fintype.mem_piFinset.mp (H.inside hx) 0
  have hlarge : ∃ t ∈ range P, P^(r+1) ≤ 2 * (T t).card := by
    by_contra! h
    have ha : 2 * H.S.card < ∑ _t ∈ range P, P^(r+1) := by
      rw [card_eq_sum_card_fiberwise maps, mul_sum]
      apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hP.ne')
      intro t ht
      apply lt_of_le_of_lt _ (h t ht)
      apply Nat.mul_le_mul_left
      apply card_le_card_of_injOn (fun x => fun j : Fin (r+1) => x j.succ)
      · intro x hx
        obtain ⟨hmem,he⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
          (fun j => Fintype.mem_piFinset.mp (H.inside hmem) j.succ),?_⟩
        change x 0 = t at he
        rw [← he]
        convert hmem using 2
        funext i
        induction i using Fin.cases <;> simp
      · intro x hx y hy he
        funext i
        induction i using Fin.cases with
        | zero => exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
        | succ j => exact congrFun he j
    rw [sum_const,card_range,smul_eq_mul,← pow_succ'] at ha
    exact ha.not_ge H.many
  obtain ⟨t,ht,hT⟩ := hlarge
  refine ⟨⟨T t,filter_subset _ _,hT,
    (fun x => H.R (Fin.cons t x)),(fun x hx => H.small _ (mem_filter.mp hx).2),?_⟩⟩
  intro b u hu
  apply le_trans _ (H.bound (t^k+b) u hu)
  apply card_le_card_of_injOn (fun z => ((Fin.cons t z.1 : Fin (r+2) → ℕ),z.2))
  · intro z hz
    obtain ⟨hp,he,hn⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hx).2,hy⟩,?_,hn⟩
    have hev : value k (Fin.cons t z.1 : Fin (r+2) → ℕ) = t^k + value k z.1 := by
      simp [value,Fin.sum_univ_succ]
    dsimp only
    rw [hev]
    linarith
  · intro z _ w _ he
    exact Prod.ext (Fin.cons_injective2 (Prod.mk.inj he).1).2 (Prod.mk.inj he).2

theorem shrink (hP : 0 < P) (H : Block k P r D B)
    {s : ℕ} (hs : s ≤ r) : Nonempty (Block k P s D B) := by
  induction hs with
  | refl => exact ⟨H⟩
  | @step t h ih => exact ih (Classical.choice (drop _ _ t _ _ hP H))

#print axioms critical
#print axioms subcritical
#print axioms shrink
end Block
end JSP269

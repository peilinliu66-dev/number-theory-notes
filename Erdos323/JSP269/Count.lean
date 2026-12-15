/-
JSP 269 (Erdős 323). Finite counting step for equal sums of powers.
The block estimate is a hypothesis of the reduction, not an axiom.
Background: Davidson and Wooley, Lemma 4.1, https://hexagonmath.org/pdf/2612.01182v1
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod

namespace JSP269

open Finset
open scoped Classical

variable {m : ℕ}

def value (k : ℕ) (x : Fin m → ℕ) : ℕ := ∑ i, x i ^ k

def box (P m : ℕ) := Fintype.piFinset (fun _ : Fin m => range P)

theorem box_card (P m : ℕ) : (box P m).card = P ^ m := by
  simp [box]

private theorem by_fibers {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β}
    (g : α → β) (h : ∀ a ∈ s, g a ∈ t) (b : ℕ)
    (hb : ∀ y ∈ t, (s.filter fun a => g a = y).card ≤ b) :
    s.card ≤ t.card * b := by
  rw [card_eq_sum_card_fiberwise (f := g) (t := t) (s := s) (fun _ ha => h _ ha)]
  exact (sum_le_sum hb).trans (by simp)

theorem diagonal_bound {α : Type} (S : Finset α) (f : α → ℕ) :
    S.card ^ 2 ≤ (S.image f).card *
      ((S ×ˢ S).filter fun z => f z.1 = f z.2).card := by
  let d := fun a => (S.filter (fun b => f b = a)).card
  have e : S.card = ∑ a ∈ S.image f, d a := card_eq_sum_card_image f S
  have c := sum_mul_sq_le_sq_mul_sq (S.image f) (fun _ => (1 : ℕ)) d
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] at c
  refine (congrArg (fun n : ℕ => n ^ 2) e).le.trans (c.trans (Nat.mul_le_mul_left _ ?_))
  let T := (S ×ˢ S).filter fun z => f z.1 = f z.2
  have eq : T.card = ∑ a ∈ S.image f, (T.filter fun z => f z.1 = a).card :=
    card_eq_sum_card_fiberwise (f := fun z => f z.1)
      (fun z hz => mem_image_of_mem _ (mem_product.mp (mem_filter.mp hz).1).1)
  change _ ≤ T.card
  rw [eq]
  refine sum_le_sum fun a _ => ?_
  let A := S.filter (fun b => f b = a)
  change A.card ^ 2 ≤ _
  rw [sq, ← card_product]
  apply card_le_card
  intro z hz
  obtain ⟨h1,h2⟩ := mem_product.mp hz
  obtain ⟨hx,he⟩ := mem_filter.mp h1
  obtain ⟨hy,he'⟩ := mem_filter.mp h2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩, he.trans he'.symm⟩,he⟩

/-- For each relevant first tuple, the exceptional values of a single coordinate
of the second tuple are contained in R x. Only the remaining values require
an estimate on the level of the signed sum of m+2 powers. -/
theorem distinct_value_bound (k P D B : ℕ) (S : Finset (Fin (m+1) → ℕ))
    (hS : S ⊆ box P (m+1)) (R : (Fin (m+1) → ℕ) → Finset ℕ)
    (hR : ∀ x ∈ S, (R x).card ≤ D)
    (hblock : ∀ b : ℕ,
      ((S ×ˢ range P).filter fun z => value k z.1 = z.2 ^ k + b ∧ z.2 ∉ R z.1).card ≤ B) :
    S.card ^ 2 ≤ (S.image (value k)).card *
       (S.card * D ^ (m+1) + (m+1) * (P^m * B)) := by
  let T := (S ×ˢ S).filter fun z => value k z.1 = value k z.2
  let A := T.filter fun z => ∀ j, z.2 j ∈ R z.1
  let U := fun j : Fin (m+1) => T.filter fun z => z.2 j ∉ R z.1
  have hA : A.card ≤ S.card * D ^ (m+1) := by
    apply by_fibers Prod.fst (fun z hz =>
      (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).1)
    intro x hx
    refine (card_le_card_of_injOn (t := Fintype.piFinset (fun _ : Fin (m+1) => R x))
      Prod.snd ?_ ?_).trans ?_
    · intro z hz
      obtain ⟨ha,he⟩ := mem_filter.mp hz
      rw [← he]
      exact Fintype.mem_piFinset.mpr (mem_filter.mp ha).2
    · intro z hz w hw he
      exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) he
    · rw [Fintype.card_piFinset_const]
      exact Nat.pow_le_pow_left (hR x hx) _
  have hU (j : Fin (m+1)) : (U j).card ≤ P ^ m * B := by
    rw [← box_card P m]
    apply by_fibers (fun z => fun i : Fin m => z.2 (j.succAbove i))
    · intro z hz
      have hy := hS (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).2
      exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hy _
    intro y _
    refine le_trans ?_ (hblock (value k y))
    apply card_le_card_of_injOn (fun z => (z.1, z.2 j))
    · intro z hz
      obtain ⟨hu,hv⟩ := mem_filter.mp hz
      obtain ⟨ht,hn⟩ := mem_filter.mp hu
      obtain ⟨hp,he⟩ := mem_filter.mp ht
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,Fintype.mem_piFinset.mp (hS hy) j⟩,?_,hn⟩
      rw [← hv, he]
      exact Fin.sum_univ_succAbove (fun i => z.2 i ^ k) j
    · intro z hz w hw h
      have h₁ : z.1 = w.1 := (Prod.mk.inj h).1
      have h₂ : z.2 j = w.2 j := (Prod.mk.inj h).2
      refine Prod.ext h₁ ?_
      apply (Fin.insertNthEquiv (fun _ : Fin (m+1) => ℕ) j).symm.injective
      exact Prod.ext h₂ ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
  have cover : T ⊆ A ∪ univ.biUnion U := by
    intro z hz
    by_cases hz' : ∀ j, z.2 j ∈ R z.1
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,hz'⟩)
    obtain ⟨j,hj⟩ := not_forall.mp hz'
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hz,hj⟩⟩)
  refine (diagonal_bound S (value k)).trans (Nat.mul_le_mul_left _
    ((card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add hA ?_))))
  exact card_biUnion_le.trans ((sum_le_sum (fun j _ => hU j)).trans (by simp))

#print axioms JSP269.distinct_value_bound
end JSP269

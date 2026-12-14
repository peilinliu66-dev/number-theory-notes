module

public import OPL.Liu757.RelayFinish

@[expose] public section

/-!
# Seven-point inverse certificates for a split arm
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Folds
def inc7 (i : Fin 7) : Fin 9 := ⟨i.val,by omega⟩
def branches (t : Finset (Fin 7)) (i j : Fin 7) : Family (Fin 9) :=
  insert (insert 7 ((t.erase i).image inc7))
    (insert (insert 8 ((t.erase j).image inc7)) (printRows inc7 (f7.erase t)))
private def table : ℕ → Fin 7 → Fin 7 → Fin 3 × (Fin 9 → Fin 9)
  | 3, 1, 0 => (0, fun i => ([5,7,8,2,0,1,4,6,3] : List (Fin 9)).get i)
  | 3, 1, 2 => (2, fun i => ([5,7,8,2,1,4,3,6,0] : List (Fin 9)).get i)
  | 3, 2, 0 => (0, fun i => ([6,7,8,1,0,2,3,5,4] : List (Fin 9)).get i)
  | 3, 2, 1 => (2, fun i => ([6,7,8,1,2,3,4,5,0] : List (Fin 9)).get i)
  | 7, 3, 0 => (0, fun i => ([5,7,8,4,0,3,2,6,1] : List (Fin 9)).get i)
  | 7, 3, 4 => (2, fun i => ([5,7,8,4,3,2,1,6,0] : List (Fin 9)).get i)
  | 7, 4, 0 => (0, fun i => ([6,7,8,3,0,4,1,5,2] : List (Fin 9)).get i)
  | 7, 4, 3 => (2, fun i => ([6,7,8,3,4,1,2,5,0] : List (Fin 9)).get i)
  | 11, 5, 0 => (0, fun i => ([3,7,8,6,0,5,2,4,1] : List (Fin 9)).get i)
  | 11, 5, 6 => (2, fun i => ([3,7,8,6,5,2,1,4,0] : List (Fin 9)).get i)
  | 11, 6, 0 => (0, fun i => ([4,7,8,5,0,6,1,3,2] : List (Fin 9)).get i)
  | 11, 6, 5 => (2, fun i => ([4,7,8,5,6,1,2,3,0] : List (Fin 9)).get i)
  | 9, 1, 3 => (1, fun i => ([2,7,8,5,3,1,0,6,4] : List (Fin 9)).get i)
  | 9, 1, 5 => (1, fun i => ([2,7,8,3,5,1,0,4,6] : List (Fin 9)).get i)
  | 9, 3, 1 => (1, fun i => ([4,7,8,5,1,3,0,6,2] : List (Fin 9)).get i)
  | 9, 3, 5 => (1, fun i => ([4,7,8,1,5,3,0,2,6] : List (Fin 9)).get i)
  | 9, 5, 1 => (1, fun i => ([6,7,8,3,1,5,0,4,2] : List (Fin 9)).get i)
  | 9, 5, 3 => (1, fun i => ([6,7,8,1,3,5,0,2,4] : List (Fin 9)).get i)
  | 12, 2, 4 => (1, fun i => ([1,7,8,6,4,2,0,5,3] : List (Fin 9)).get i)
  | 12, 2, 6 => (1, fun i => ([1,7,8,4,6,2,0,3,5] : List (Fin 9)).get i)
  | 12, 4, 2 => (1, fun i => ([3,7,8,6,2,4,0,5,1] : List (Fin 9)).get i)
  | 12, 4, 6 => (1, fun i => ([3,7,8,2,6,4,0,1,5] : List (Fin 9)).get i)
  | 12, 6, 2 => (1, fun i => ([5,7,8,4,2,6,0,3,1] : List (Fin 9)).get i)
  | 12, 6, 4 => (1, fun i => ([5,7,8,2,4,6,0,1,3] : List (Fin 9)).get i)
  | 3, 0, 1 => (0, fun i => ([5,8,7,2,0,1,4,6,3] : List (Fin 9)).get i)
  | 3, 0, 2 => (0, fun i => ([6,8,7,1,0,2,3,5,4] : List (Fin 9)).get i)
  | 7, 0, 3 => (0, fun i => ([5,8,7,4,0,3,2,6,1] : List (Fin 9)).get i)
  | 7, 0, 4 => (0, fun i => ([6,8,7,3,0,4,1,5,2] : List (Fin 9)).get i)
  | 11, 0, 5 => (0, fun i => ([3,8,7,6,0,5,2,4,1] : List (Fin 9)).get i)
  | 11, 0, 6 => (0, fun i => ([4,8,7,5,0,6,1,3,2] : List (Fin 9)).get i)
  | _,_,_ => (0,id)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000
private theorem found : ∀ t ∈ f7, ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
    let P := table (t.sum Fin.val) i j
    Function.Injective P.2 ∧ printRows P.2 (Block.base P.1) = branches t i j ∧
      Block.interior.image P.2 = Finset.univ.image inc7 := by
  unfold Function.Injective
  decide +kernel

lemma branches_block {t : Finset (Fin 7)} {i j : Fin 7}
    (ht : t ∈ f7) (hi : i ∈ t) (hj : j ∈ t) (hne : i ≠ j) :
    ∃ l σ, Function.Injective σ ∧ printRows σ (Block.base l) = branches t i j ∧
      Block.interior.image σ = Finset.univ.image inc7 := by
  exact ⟨_,_,found t ht i hi j hj hne⟩

lemma opposite : ∀ t ∈ f7, ∀ i : Fin 7, i ∉ t →
    ∃ j : Fin 7, IsTransversal (f7.erase t) {i,j} := by
  unfold IsTransversal
  decide +kernel

lemma all : verts f7 = Finset.univ := by decide +kernel
lemma sizes : ∀ t ∈ f7, t.card = 3 ∧ (f7.erase t).card = 4 ∧
    verts (f7.erase t) = Finset.univ := by decide +kernel
end Folds
end Liu757

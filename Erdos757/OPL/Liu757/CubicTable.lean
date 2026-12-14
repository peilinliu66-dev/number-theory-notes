module

public import OPL.Liu757.WeakBlocks

@[expose] public section

/-!
# Kernel-checked local certificates for cubic extensions, cf. §6.2
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



namespace Block

def faces : Fin 3 → Family (Fin 9)
  | 0 => {{3},{4},{5},{6},{7},{8},{0},{3,8},{3,0},{4,5},{5,6},{5,7},{6,0},{7,8}}
  | 1 => {{3},{4},{5},{6},{7},{8},{0},{3,8},{3,0},{4,5},{4,7},{4,0},{5,7},{5,8}}
  | 2 => {{3},{4},{5},{6},{7},{8},{0},{3,4},{3,6},{3,0},{4,5},{4,7},{5,0},{6,7}}

def Obstruct (t : Fin 3) (W : Family (Fin 9)) : Prop :=
  (t=0 ∧ (W = {{3,8},{5,7},{6,0}} ∨ W = {{3,0},{5,6},{7,8}})) ∨
  (t=1 ∧ (W = {{3,8},{4,0},{5,7}} ∨ W = {{3,0},{4,7},{5,8}})) ∨
  (t=2 ∧ (W = {{3,6},{4,7},{5,0}} ∨ W = {{3,0},{4,5},{6,7}} ∨
    W = {{3},{5},{7}} ∨ W = {{4},{6},{0}}))

instance (t : Fin 3) (W : Family (Fin 9)) : Decidable (Obstruct t W) := by
  unfold Obstruct;infer_instance

set_option maxRecDepth 24000
set_option maxHeartbeats 100000000

theorem face_table : ∀ t, ∀ i ∈ interior, ∀ j ∈ interior,
    (i = j ∨ ∀ e ∈ base t, i ∈ e → j ∉ e) → {i,j} ∈ faces t := by decide +kernel

theorem two_table : ∀ t, ∀ A ∈ faces t, ∀ B ∈ faces t,
    Disjoint A B → 3 ≤ A.card + B.card → ∀ u ∈ ends,
    ∃ T ∈ plain t ∪ side t u, (T ∩ A).Nonempty ∧ (T ∩ B).Nonempty := by decide +kernel

def freePair (t : Fin 3) (A B C : Finset (Fin 9)) : Prop :=
  A.card = 1 ∧ ∃ T ∈ plain t, (T ∩ B).Nonempty ∧ (T ∩ C).Nonempty

instance (t) (A B C : Finset (Fin 9)) : Decidable (freePair t A B C) := by
  unfold freePair;infer_instance

def someEnd (t : Fin 3) (A B C : Finset (Fin 9)) : Prop :=
  ∃ u ∈ ends, ∃ T ∈ plain t ∪ side t u,
    (T ∩ A).Nonempty ∧ (T ∩ B).Nonempty ∧ (T ∩ C).Nonempty

instance (t) (A B C : Finset (Fin 9)) : Decidable (someEnd t A B C) := by
  unfold someEnd;infer_instance

def trio (t : Fin 3) (A B C : Finset (Fin 9)) : Prop :=
    freePair t A B C ∨ freePair t B A C ∨ freePair t C A B ∨
      someEnd t A B C ∨ Obstruct t {A,B,C}

instance (t) (A B C : Finset (Fin 9)) : Decidable (trio t A B C) := by
  unfold trio; infer_instance

set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 10000
private theorem tri_0_0 : ∀ B ∈ faces 0, ∀ C ∈ faces 0, Disjoint ({3} : Finset (Fin 9)) B → Disjoint ({3} : Finset (Fin 9)) C → Disjoint B C → trio 0 {3} B C := by decide +kernel
private theorem tri_0_1 : ∀ B ∈ faces 0, ∀ C ∈ faces 0, Disjoint ({4} : Finset (Fin 9)) B → Disjoint ({4} : Finset (Fin 9)) C → Disjoint B C → trio 0 {4} B C := by decide +kernel
private theorem tri_0_2 : ∀ B ∈ faces 0, ∀ C ∈ faces 0, Disjoint ({5} : Finset (Fin 9)) B → Disjoint ({5} : Finset (Fin 9)) C → Disjoint B C → trio 0 {5} B C := by decide +kernel
private theorem tri_0_3 : ∀ B ∈ faces 0, ∀ C ∈ faces 0, Disjoint ({6} : Finset (Fin 9)) B → Disjoint ({6} : Finset (Fin 9)) C → Disjoint B C → trio 0 {6} B C := by decide +kernel
private theorem tri_0_4 : ∀ B ∈ faces 0, ∀ C ∈ faces 0, Disjoint ({7} : Finset (Fin 9)) B → Disjoint ({7} : Finset (Fin 9)) C → Disjoint B C → trio 0 {7} B C := by decide +kernel
private theorem tri_0_5 : ∀ B ∈ faces 0, ∀ C ∈ faces 0, Disjoint ({8} : Finset (Fin 9)) B → Disjoint ({8} : Finset (Fin 9)) C → Disjoint B C → trio 0 {8} B C := by decide +kernel
private theorem tri_0_6 : ∀ B ∈ faces 0, ∀ C ∈ faces 0, Disjoint ({0} : Finset (Fin 9)) B → Disjoint ({0} : Finset (Fin 9)) C → Disjoint B C → trio 0 {0} B C := by decide +kernel
private theorem tri_0_7 : ∀ B ∈ faces 0, ∀ C ∈ faces 0, Disjoint ({3,8} : Finset (Fin 9)) B → Disjoint ({3,8} : Finset (Fin 9)) C → Disjoint B C → trio 0 {3,8} B C := by decide +kernel
private theorem tri_0_8 : ∀ B ∈ faces 0, ∀ C ∈ faces 0, Disjoint ({3,0} : Finset (Fin 9)) B → Disjoint ({3,0} : Finset (Fin 9)) C → Disjoint B C → trio 0 {3,0} B C := by decide +kernel
private theorem tri_0_9 : ∀ B ∈ faces 0, ∀ C ∈ faces 0, Disjoint ({4,5} : Finset (Fin 9)) B → Disjoint ({4,5} : Finset (Fin 9)) C → Disjoint B C → trio 0 {4,5} B C := by decide +kernel
private theorem tri_0_10 : ∀ B ∈ faces 0, ∀ C ∈ faces 0, Disjoint ({5,6} : Finset (Fin 9)) B → Disjoint ({5,6} : Finset (Fin 9)) C → Disjoint B C → trio 0 {5,6} B C := by decide +kernel
private theorem tri_0_11 : ∀ B ∈ faces 0, ∀ C ∈ faces 0, Disjoint ({5,7} : Finset (Fin 9)) B → Disjoint ({5,7} : Finset (Fin 9)) C → Disjoint B C → trio 0 {5,7} B C := by decide +kernel
private theorem tri_0_12 : ∀ B ∈ faces 0, ∀ C ∈ faces 0, Disjoint ({6,0} : Finset (Fin 9)) B → Disjoint ({6,0} : Finset (Fin 9)) C → Disjoint B C → trio 0 {6,0} B C := by decide +kernel
private theorem tri_0_13 : ∀ B ∈ faces 0, ∀ C ∈ faces 0, Disjoint ({7,8} : Finset (Fin 9)) B → Disjoint ({7,8} : Finset (Fin 9)) C → Disjoint B C → trio 0 {7,8} B C := by decide +kernel
private theorem tri_1_0 : ∀ B ∈ faces 1, ∀ C ∈ faces 1, Disjoint ({3} : Finset (Fin 9)) B → Disjoint ({3} : Finset (Fin 9)) C → Disjoint B C → trio 1 {3} B C := by decide +kernel
private theorem tri_1_1 : ∀ B ∈ faces 1, ∀ C ∈ faces 1, Disjoint ({4} : Finset (Fin 9)) B → Disjoint ({4} : Finset (Fin 9)) C → Disjoint B C → trio 1 {4} B C := by decide +kernel
private theorem tri_1_2 : ∀ B ∈ faces 1, ∀ C ∈ faces 1, Disjoint ({5} : Finset (Fin 9)) B → Disjoint ({5} : Finset (Fin 9)) C → Disjoint B C → trio 1 {5} B C := by decide +kernel
private theorem tri_1_3 : ∀ B ∈ faces 1, ∀ C ∈ faces 1, Disjoint ({6} : Finset (Fin 9)) B → Disjoint ({6} : Finset (Fin 9)) C → Disjoint B C → trio 1 {6} B C := by decide +kernel
private theorem tri_1_4 : ∀ B ∈ faces 1, ∀ C ∈ faces 1, Disjoint ({7} : Finset (Fin 9)) B → Disjoint ({7} : Finset (Fin 9)) C → Disjoint B C → trio 1 {7} B C := by decide +kernel
private theorem tri_1_5 : ∀ B ∈ faces 1, ∀ C ∈ faces 1, Disjoint ({8} : Finset (Fin 9)) B → Disjoint ({8} : Finset (Fin 9)) C → Disjoint B C → trio 1 {8} B C := by decide +kernel
private theorem tri_1_6 : ∀ B ∈ faces 1, ∀ C ∈ faces 1, Disjoint ({0} : Finset (Fin 9)) B → Disjoint ({0} : Finset (Fin 9)) C → Disjoint B C → trio 1 {0} B C := by decide +kernel
private theorem tri_1_7 : ∀ B ∈ faces 1, ∀ C ∈ faces 1, Disjoint ({3,8} : Finset (Fin 9)) B → Disjoint ({3,8} : Finset (Fin 9)) C → Disjoint B C → trio 1 {3,8} B C := by decide +kernel
private theorem tri_1_8 : ∀ B ∈ faces 1, ∀ C ∈ faces 1, Disjoint ({3,0} : Finset (Fin 9)) B → Disjoint ({3,0} : Finset (Fin 9)) C → Disjoint B C → trio 1 {3,0} B C := by decide +kernel
private theorem tri_1_9 : ∀ B ∈ faces 1, ∀ C ∈ faces 1, Disjoint ({4,5} : Finset (Fin 9)) B → Disjoint ({4,5} : Finset (Fin 9)) C → Disjoint B C → trio 1 {4,5} B C := by decide +kernel
private theorem tri_1_10 : ∀ B ∈ faces 1, ∀ C ∈ faces 1, Disjoint ({4,7} : Finset (Fin 9)) B → Disjoint ({4,7} : Finset (Fin 9)) C → Disjoint B C → trio 1 {4,7} B C := by decide +kernel
private theorem tri_1_11 : ∀ B ∈ faces 1, ∀ C ∈ faces 1, Disjoint ({4,0} : Finset (Fin 9)) B → Disjoint ({4,0} : Finset (Fin 9)) C → Disjoint B C → trio 1 {4,0} B C := by decide +kernel
private theorem tri_1_12 : ∀ B ∈ faces 1, ∀ C ∈ faces 1, Disjoint ({5,7} : Finset (Fin 9)) B → Disjoint ({5,7} : Finset (Fin 9)) C → Disjoint B C → trio 1 {5,7} B C := by decide +kernel
private theorem tri_1_13 : ∀ B ∈ faces 1, ∀ C ∈ faces 1, Disjoint ({5,8} : Finset (Fin 9)) B → Disjoint ({5,8} : Finset (Fin 9)) C → Disjoint B C → trio 1 {5,8} B C := by decide +kernel
private theorem tri_2_0 : ∀ B ∈ faces 2, ∀ C ∈ faces 2, Disjoint ({3} : Finset (Fin 9)) B → Disjoint ({3} : Finset (Fin 9)) C → Disjoint B C → trio 2 {3} B C := by decide +kernel
private theorem tri_2_1 : ∀ B ∈ faces 2, ∀ C ∈ faces 2, Disjoint ({4} : Finset (Fin 9)) B → Disjoint ({4} : Finset (Fin 9)) C → Disjoint B C → trio 2 {4} B C := by decide +kernel
private theorem tri_2_2 : ∀ B ∈ faces 2, ∀ C ∈ faces 2, Disjoint ({5} : Finset (Fin 9)) B → Disjoint ({5} : Finset (Fin 9)) C → Disjoint B C → trio 2 {5} B C := by decide +kernel
private theorem tri_2_3 : ∀ B ∈ faces 2, ∀ C ∈ faces 2, Disjoint ({6} : Finset (Fin 9)) B → Disjoint ({6} : Finset (Fin 9)) C → Disjoint B C → trio 2 {6} B C := by decide +kernel
private theorem tri_2_4 : ∀ B ∈ faces 2, ∀ C ∈ faces 2, Disjoint ({7} : Finset (Fin 9)) B → Disjoint ({7} : Finset (Fin 9)) C → Disjoint B C → trio 2 {7} B C := by decide +kernel
private theorem tri_2_5 : ∀ B ∈ faces 2, ∀ C ∈ faces 2, Disjoint ({8} : Finset (Fin 9)) B → Disjoint ({8} : Finset (Fin 9)) C → Disjoint B C → trio 2 {8} B C := by decide +kernel
private theorem tri_2_6 : ∀ B ∈ faces 2, ∀ C ∈ faces 2, Disjoint ({0} : Finset (Fin 9)) B → Disjoint ({0} : Finset (Fin 9)) C → Disjoint B C → trio 2 {0} B C := by decide +kernel
private theorem tri_2_7 : ∀ B ∈ faces 2, ∀ C ∈ faces 2, Disjoint ({3,4} : Finset (Fin 9)) B → Disjoint ({3,4} : Finset (Fin 9)) C → Disjoint B C → trio 2 {3,4} B C := by decide +kernel
private theorem tri_2_8 : ∀ B ∈ faces 2, ∀ C ∈ faces 2, Disjoint ({3,6} : Finset (Fin 9)) B → Disjoint ({3,6} : Finset (Fin 9)) C → Disjoint B C → trio 2 {3,6} B C := by decide +kernel
private theorem tri_2_9 : ∀ B ∈ faces 2, ∀ C ∈ faces 2, Disjoint ({3,0} : Finset (Fin 9)) B → Disjoint ({3,0} : Finset (Fin 9)) C → Disjoint B C → trio 2 {3,0} B C := by decide +kernel
private theorem tri_2_10 : ∀ B ∈ faces 2, ∀ C ∈ faces 2, Disjoint ({4,5} : Finset (Fin 9)) B → Disjoint ({4,5} : Finset (Fin 9)) C → Disjoint B C → trio 2 {4,5} B C := by decide +kernel
private theorem tri_2_11 : ∀ B ∈ faces 2, ∀ C ∈ faces 2, Disjoint ({4,7} : Finset (Fin 9)) B → Disjoint ({4,7} : Finset (Fin 9)) C → Disjoint B C → trio 2 {4,7} B C := by decide +kernel
private theorem tri_2_12 : ∀ B ∈ faces 2, ∀ C ∈ faces 2, Disjoint ({5,0} : Finset (Fin 9)) B → Disjoint ({5,0} : Finset (Fin 9)) C → Disjoint B C → trio 2 {5,0} B C := by decide +kernel
private theorem tri_2_13 : ∀ B ∈ faces 2, ∀ C ∈ faces 2, Disjoint ({6,7} : Finset (Fin 9)) B → Disjoint ({6,7} : Finset (Fin 9)) C → Disjoint B C → trio 2 {6,7} B C := by decide +kernel
theorem three_table : ∀ t, ∀ A ∈ faces t, ∀ B ∈ faces t, ∀ C ∈ faces t,
    Disjoint A B → Disjoint A C → Disjoint B C → trio t A B C := by
  intro t A hA
  fin_cases t
  · change A ∈ faces 0 at hA
    simp only [faces,Finset.mem_insert,Finset.mem_singleton] at hA
    rcases hA with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact tri_0_0
    · exact tri_0_1
    · exact tri_0_2
    · exact tri_0_3
    · exact tri_0_4
    · exact tri_0_5
    · exact tri_0_6
    · exact tri_0_7
    · exact tri_0_8
    · exact tri_0_9
    · exact tri_0_10
    · exact tri_0_11
    · exact tri_0_12
    · exact tri_0_13
  · change A ∈ faces 1 at hA
    simp only [faces,Finset.mem_insert,Finset.mem_singleton] at hA
    rcases hA with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact tri_1_0
    · exact tri_1_1
    · exact tri_1_2
    · exact tri_1_3
    · exact tri_1_4
    · exact tri_1_5
    · exact tri_1_6
    · exact tri_1_7
    · exact tri_1_8
    · exact tri_1_9
    · exact tri_1_10
    · exact tri_1_11
    · exact tri_1_12
    · exact tri_1_13
  · change A ∈ faces 2 at hA
    simp only [faces,Finset.mem_insert,Finset.mem_singleton] at hA
    rcases hA with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact tri_2_0
    · exact tri_2_1
    · exact tri_2_2
    · exact tri_2_3
    · exact tri_2_4
    · exact tri_2_5
    · exact tri_2_6
    · exact tri_2_7
    · exact tri_2_8
    · exact tri_2_9
    · exact tri_2_10
    · exact tri_2_11
    · exact tri_2_12
    · exact tri_2_13

end Block
end Liu757

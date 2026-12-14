module

public import OPL.Liu757.Splint

@[expose] public section

/-!
# Nine local cover comparisons on Q replace the partition search
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


def rim8 (i : Fin 6) : Fin 8 := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
lemma rim8_inj : Function.Injective rim8 := by decide +kernel
lemma rim8_exact : (Finset.univ.image rim8) = endsC q8 := by decide +kernel
lemma rim8_low : ∀ i : Fin 6, rim8 i ∈ endsC q8 := by decide +kernel

def checkPivot (R : Family α) (p q v t : α) (L₀ : List (Finset α)) : Prop :=
  ∀ s ∈ (verts R).powerset, t ∈ s → v ∉ s → (∀ e ∈ R, (e ∩ s).Nonempty) →
    ∃ u ∈ L₀, u ⊆ endsC R ∧ u.card ≤ s.card ∧ v ∈ u ∧
      (∀ e ∈ R, (e ∩ u).Nonempty) ∧
      (∀ j ∈ endsC R, j ∈ s → j ≠ p → j ≠ q → j ∈ u) ∧
      (p ∈ s ∨ q ∈ s → p ∈ u ∨ q ∈ u)

set_option synthInstance.maxSize 3000 in
instance (R : Family α) (p q v t : α) (L₀ : List (Finset α)) :
    Decidable (checkPivot R p q v t L₀) := by unfold checkPivot;infer_instance

lemma pivot_done {p q v t : α} {L₀ : List (Finset α)}
    (h : checkPivot A p q v t L₀) : Pivot A p q v t := by
  intro s hs ht hv hc
  obtain ⟨u,_,hu,hrest⟩ := h s hs ht hv hc
  exact ⟨u,Finset.mem_powerset.mpr hu,hrest⟩

lemma stepQ : Pivot q8 0 2 1 3 :=
  pivot_done (L₀:=[{1,3,5},{0,1,3,4},{0,1,3,5},{0,1,3,4,5}]) (by decide +kernel)
lemma acrossQ : Pivot q8 0 3 1 3 :=
  pivot_done (L₀:=[{1,3,5},{1,2,3,5},{0,1,2,4},{0,1,2,4,5}]) (by decide +kernel)

def spin (i : Fin 6) (j : Fin 8) : Fin 8 :=
  if j.val < 6 then rim8 (i + (⟨j.val % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6))
  else if i.val % 2 = 0 then j else if j.val = 6 then 7 else 6

lemma rotates : ∀ i : Fin 6, Function.Injective (spin i) ∧ printRows (spin i) q8 = q8 ∧
    spin i 0 = rim8 i ∧ spin i 1 = rim8 (i+1) ∧ spin i 2 = rim8 (i+2) ∧
    spin i 3 = rim8 (i+3) := by decide +kernel

lemma qnext : ∀ i : Fin 6, rim8 i ≠ rim8 (i+1) ∧
    ∃ e ∈ q8, rim8 i ∈ e ∧ rim8 (i+1) ∈ e := by decide +kernel

lemma cycle6 {P : Fin 6 → Prop} (next : ∀ i, P i → P (i+1)) (i : Fin 6) (hi : P i) :
    ∀ j, P j := by
  intro j
  have hh : ∀ u v : Fin 6, v = u ∨ v = u+1 ∨ v = u+1+1 ∨ v = u+1+1+1 ∨
      v = u+1+1+1+1 ∨ v = u+1+1+1+1+1 := by decide +kernel
  rcases hh i j with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hi
  · exact next _ hi
  · exact next _ (next _ hi)
  · exact next _ (next _ (next _ hi))
  · exact next _ (next _ (next _ (next _ hi)))
  exact next _ (next _ (next _ (next _ (next _ hi))))

end Liu757

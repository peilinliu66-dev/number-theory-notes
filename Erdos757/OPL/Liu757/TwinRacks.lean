module

public import OPL.Liu757.Marina

@[expose] public section

/-!
# Each six-hit event forces two distinct F cores on at most ten names
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


open Block
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
theorem Block.Obstruct.twinsOf {t : Fin 3} {W : Family (Fin 9)} (h : Obstruct t W) :
    Needle W t ∨ ((∀ e ∈ W, e.card = 2) ∧ ∃ i j : Fin 7 → Option (Fin 9),
      Function.Injective i ∧ Function.Injective j ∧ printRows i f7 ⊆ rack W t ∧
      printRows j f7 ⊆ rack W t ∧ printRows i f7 ≠ printRows j f7) := by
  rcases h with (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl|rfl|rfl⟩)
  · refine Or.inr ⟨by decide +kernel, (fun i : Fin 7 => ([some 0, none, some 6, some 7, some 4, some 5, some 8] : List (Option (Fin 9)))[i.val]'i.isLt), (fun i : Fin 7 => ([some 6, none, some 0, some 8, some 4, some 3, some 7] : List (Option (Fin 9)))[i.val]'i.isLt),?_,?_,?_,?_,?_⟩
    · unfold Function.Injective;decide +kernel
    · unfold Function.Injective;decide +kernel
    all_goals decide +kernel
  · refine Or.inr ⟨by decide +kernel, (fun i : Fin 7 => ([some 7, none, some 8, some 3, some 6, some 0, some 4] : List (Option (Fin 9)))[i.val]'i.isLt), (fun i : Fin 7 => ([some 8, none, some 7, some 6, some 4, some 5, some 0] : List (Option (Fin 9)))[i.val]'i.isLt),?_,?_,?_,?_,?_⟩
    · unfold Function.Injective;decide +kernel
    · unfold Function.Injective;decide +kernel
    all_goals decide +kernel
  · refine Or.inr ⟨by decide +kernel, (fun i : Fin 7 => ([some 0, none, some 4, some 7, some 8, some 5, some 6] : List (Option (Fin 9)))[i.val]'i.isLt), (fun i : Fin 7 => ([some 7, none, some 5, some 8, some 0, some 3, some 6] : List (Option (Fin 9)))[i.val]'i.isLt),?_,?_,?_,?_,?_⟩
    · unfold Function.Injective;decide +kernel
    · unfold Function.Injective;decide +kernel
    all_goals decide +kernel
  · refine Or.inr ⟨by decide +kernel, (fun i : Fin 7 => ([some 0, none, some 3, some 8, some 7, some 5, some 6] : List (Option (Fin 9)))[i.val]'i.isLt), (fun i : Fin 7 => ([some 7, none, some 4, some 3, some 6, some 0, some 8] : List (Option (Fin 9)))[i.val]'i.isLt),?_,?_,?_,?_,?_⟩
    · unfold Function.Injective;decide +kernel
    · unfold Function.Injective;decide +kernel
    all_goals decide +kernel
  · refine Or.inr ⟨by decide +kernel, (fun i : Fin 7 => ([some 0, none, some 5, some 7, some 8, some 4, some 6] : List (Option (Fin 9)))[i.val]'i.isLt), (fun i : Fin 7 => ([some 5, none, some 0, some 6, some 8, some 3, some 7] : List (Option (Fin 9)))[i.val]'i.isLt),?_,?_,?_,?_,?_⟩
    · unfold Function.Injective;decide +kernel
    · unfold Function.Injective;decide +kernel
    all_goals decide +kernel
  · refine Or.inr ⟨by decide +kernel, (fun i : Fin 7 => ([some 6, none, some 7, some 5, some 8, some 4, some 0] : List (Option (Fin 9)))[i.val]'i.isLt), (fun i : Fin 7 => ([some 7, none, some 6, some 3, some 5, some 0, some 8] : List (Option (Fin 9)))[i.val]'i.isLt),?_,?_,?_,?_,?_⟩
    · unfold Function.Injective;decide +kernel
    · unfold Function.Injective;decide +kernel
    all_goals decide +kernel
  · refine Or.inl ⟨{3,5,7},?_⟩;decide +kernel
  · refine Or.inl ⟨{4,6,0},?_⟩;decide +kernel
end Liu757


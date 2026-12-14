module

public import OPL.Liu757.Sources

@[expose] public section

/-!
# Kernel certificates for the six exceptional complete link lists
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Block

def rack (W : Family (Fin 9)) (t : Fin 3) : Family (Option (Fin 9)) :=
  (base t).image (Finset.image some) ∪ W.image (fun e => insert none (e.image some))

def SplitArms (W : Family (Fin 9)) (t : Fin 3) : Prop :=
  (∀ e ∈ W, e.card = 2) ∧ ∃ g : Fin 7 → Option (Fin 9),
    Function.Injective g ∧ embeds f7 g (rack W t) ∧
      ∃ j, 4 ≤ deg (rack W t) (g j)

def Needle (W : Family (Fin 9)) (t : Fin 3) : Prop :=
  ∃ e ∈ base t, e ⊆ interior ∧ 8 ∉ e ∧ W = e.image (fun i => {i}) ∧
    4 ≤ deg (base t) 8 ∧ ∀ f ∈ base t, ¬Disjoint f e → f = e ∨ 8 ∈ f

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

theorem Obstruct.blade {t : Fin 3} {W : Family (Fin 9)} (h : Obstruct t W) :
    SplitArms W t ∨ Needle W t := by
  rcases h with (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl|rfl|rfl⟩)
  · refine Or.inl ⟨by decide +kernel, (fun i : Fin 7 => ([none, some 3, some 8, some 6, some 0, some 7, some 5] : List (Option (Fin 9)))[i.val]'i.isLt),?_,?_,1,?_⟩
    · unfold Function.Injective;decide +kernel
    · unfold embeds;decide +kernel
    · decide +kernel
  · refine Or.inl ⟨by decide +kernel, (fun i : Fin 7 => ([none, some 3, some 0, some 6, some 5, some 7, some 8] : List (Option (Fin 9)))[i.val]'i.isLt),?_,?_,1,?_⟩
    · unfold Function.Injective;decide +kernel
    · unfold embeds;decide +kernel
    · decide +kernel
  · refine Or.inl ⟨by decide +kernel, (fun i : Fin 7 => ([some 8, some 3, none, some 6, some 4, some 7, some 0] : List (Option (Fin 9)))[i.val]'i.isLt),?_,?_,1,?_⟩
    · unfold Function.Injective;decide +kernel
    · unfold embeds;decide +kernel
    · decide +kernel
  · refine Or.inl ⟨by decide +kernel, (fun i : Fin 7 => ([some 0, some 3, none, some 6, some 5, some 7, some 8] : List (Option (Fin 9)))[i.val]'i.isLt),?_,?_,1,?_⟩
    · unfold Function.Injective;decide +kernel
    · unfold embeds;decide +kernel
    · decide +kernel
  · refine Or.inl ⟨by decide +kernel, (fun i : Fin 7 => ([some 5, some 8, some 6, some 7, some 3, some 0, none] : List (Option (Fin 9)))[i.val]'i.isLt),?_,?_,1,?_⟩
    · unfold Function.Injective;decide +kernel
    · unfold embeds;decide +kernel
    · decide +kernel
  · refine Or.inl ⟨by decide +kernel, (fun i : Fin 7 => ([some 7, some 8, some 0, some 5, some 3, some 6, none] : List (Option (Fin 9)))[i.val]'i.isLt),?_,?_,1,?_⟩
    · unfold Function.Injective;decide +kernel
    · unfold embeds;decide +kernel
    · decide +kernel
  · refine Or.inr ⟨{3,5,7},?_⟩;decide +kernel
  · refine Or.inr ⟨{4,6,0},?_⟩;decide +kernel

end Block
end Liu757

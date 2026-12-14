module

public import OPL.Liu757.AttachRows

@[expose] public section

/-!
# Certificates for the two possible overlap shapes
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


variable {β : Type*} [DecidableEq β] {R₀ T₀ : Family β} {s₀ : Finset β} {φ : β → α}


def sevenU : Family (Fin 8) := insert {0,2,4} q8
def eightK : Family (Fin 9) :=
  {{0,1,6},{0,3,8},{0,5,7},{1,2,7},{1,4,8},{2,3,6},{3,4,7},{4,5,6}}

def pairF : List (Fin 8 → Option (Fin 7)) :=
  [(fun i => match i.val with | 0 => some 0 | 1 => some 3 | 2 => some 1 | 3 => none | 4 => some 2 | 5 => some 6 | 6 => some 4 | _ => some 5),
   (fun i => match i.val with | 0 => some 0 | 1 => some 2 | 2 => some 4 | 3 => none | 4 => some 3 | 5 => some 5 | 6 => some 1 | _ => some 6),
   (fun i => match i.val with | 0 => some 0 | 1 => some 4 | 2 => some 2 | 3 => none | 4 => some 1 | 5 => some 5 | 6 => some 3 | _ => some 6),
   (fun i => match i.val with | 0 => some 0 | 1 => some 2 | 2 => some 6 | 3 => none | 4 => some 5 | 5 => some 3 | 6 => some 1 | _ => some 4),
   (fun i => match i.val with | 0 => some 0 | 1 => some 1 | 2 => some 3 | 3 => none | 4 => some 4 | 5 => some 6 | 6 => some 2 | _ => some 5),
   (fun i => match i.val with | 0 => some 0 | 1 => some 1 | 2 => some 5 | 3 => none | 4 => some 6 | 5 => some 4 | 6 => some 2 | _ => some 3)]

def pairQ : List (Fin 9 → Option (Fin 8)) :=
  [(fun i => match i.val with | 0 => some 0 | 1 => some 1 | 2 => some 2 | 3 => some 3 | 4 => some 4 | 5 => some 5 | 6 => some 6 | 7 => some 7 | _ => none),
   (fun i => match i.val with | 0 => some 0 | 1 => some 5 | 2 => some 4 | 3 => some 3 | 4 => some 2 | 5 => some 1 | 6 => some 7 | 7 => some 6 | _ => none),
   (fun i => match i.val with | 0 => some 1 | 1 => some 2 | 2 => some 3 | 3 => some 4 | 4 => some 5 | 5 => some 0 | 6 => some 7 | 7 => some 6 | _ => none)]

def coveredPairs {γ : Type*} (R : Family β) (T : Family γ) (L : List (γ → Option β)) : Prop :=
  ∀ s ∈ loose R 2, ∀ t ∈ loose R 2, permits R s t →
    ∃ f ∈ L, meetPair R s t = printRows f T

instance {γ : Type*} (R : Family β) (T : Family γ) (L : List (γ → Option β)) :
    Decidable (coveredPairs R T L) := by
  unfold coveredPairs
  infer_instance

set_option maxHeartbeats 10000000

lemma listF : coveredPairs f7 sevenU pairF := by decide +kernel
lemma listQ : coveredPairs q8 eightK pairQ := by decide +kernel
def cleanMap {γ : Type*} (L : List (γ → β)) : Prop := ∀ f ∈ L, Function.Injective f
instance {γ : Type*} [Fintype γ] [DecidableEq γ] (L : List (γ → β)) : Decidable (cleanMap L) := by unfold cleanMap; infer_instance
lemma injF : cleanMap pairF := by decide +kernel
lemma injQ : cleanMap pairQ := by decide +kernel

lemma singleQ : ∀ s ∈ loose q8 3,
    insert s q8 = sevenU ∨ insert s q8 = printRows (fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 2 | 6 => 6 | _ => 7) sevenU := by
  decide +kernel

end Liu757

module

public import OPL.Liu757.NipNumbers

@[expose] public section

/-!
# Finite W tests: two bridges, and access from each terminal after one outside removal
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


set_option synthInstance.maxSize 6000

def Tether (U V e : Finset α) : Prop := ¬Disjoint e U ∧ ¬Disjoint e V

instance : Decidable (Tether U V e) := by unfold Tether;infer_instance

def Paths (U V : Finset α) (F : Family α) : Prop :=
  (∃ e ∈ F, ∃ f ∈ F, e ≠ f ∧ Tether U V e ∧ Tether U V f) ∧
  ∀ i ∈ U, ∀ e ∈ insert ∅ F, i ∉ e → ∃ f ∈ F, f ≠ e ∧ i ∈ f ∧
    ∃ g ∈ F, g ≠ e ∧ ¬Disjoint f g ∧ ¬Disjoint g V

instance : Decidable (Paths U V F) := by unfold Paths;infer_instance

def RimPaths (R : Family α) : Prop :=
  ∀ i ∈ verts R, deg R i = 2 → ∀ e ∈ R, i ∈ e →
    ∀ f ∈ R, i ∈ f → e ≠ f → Paths (e.erase i) (f.erase i) (del R {i})
instance : Decidable (RimPaths A) := by unfold RimPaths;infer_instance

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 6000
lemma f7_paths : RimPaths f7 := by decide +kernel
lemma q8_paths : RimPaths q8 := by decide +kernel

structure Runway (B : Family α) (U V : Finset α) (F : Family α) : Prop where
  forward : Jumper B U V F
  backward : Jumper B V U F
  bridges : ∃ e ∈ F, ∃ f ∈ F, e ≠ f ∧ Tether U V e ∧ Tether U V f
  route : ∀ i ∈ U, ∀ e : Finset α, i ∉ e → ∃ f ∈ F, f ≠ e ∧ i ∈ f ∧
    ∃ g ∈ F, g ≠ e ∧ ¬Disjoint f g ∧ ¬Disjoint g V

end Liu757

module

public import OPL.Liu757.BerthRank

@[expose] public section

/-!
# Finite W witnesses have a genuine seed closing onto the other side by two-point saturation
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


set_option synthInstance.maxSize 15000
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000

def Web (U V : Finset α) (F : Family α) : Prop :=
  (∀ i ∈ verts F, i ∈ V ∨ ∃ e ∈ F, i ∈ e ∧ ¬Disjoint e U) ∧
  ∃ e ∈ F, ¬Disjoint e U ∧
    ∀ D ∈ F.powerset, e ∈ D → V ⊆ verts D ∨
      ∃ g ∈ F, g ∉ D ∧ ∃ i ∈ g, i ∈ verts D ∧ i ∉ U ∧
        (¬Disjoint g U ∨ ∃ j ∈ g, j ∈ verts D ∧ j ∉ U ∧ i ≠ j)
instance : Decidable (Web U V F) := by unfold Web;infer_instance

def RimWeb (R : Family α) : Prop :=
  ∀ i ∈ verts R, deg R i = 2 → ∀ e ∈ R, i ∈ e →
    ∀ f ∈ R, i ∈ f → e ≠ f → Web (e.erase i) (f.erase i) (del R {i})
instance : Decidable (RimWeb A) := by unfold RimWeb;infer_instance
lemma f7_web : RimWeb f7 := by decide +kernel
lemma q8_web : RimWeb q8 := by decide +kernel
end Liu757

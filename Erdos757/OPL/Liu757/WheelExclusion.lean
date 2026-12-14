module

public import OPL.Liu757.NoRefit

@[expose] public section

/-!
# Exclusion of an F with all vertices essential
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


attribute [local irreducible] f7
lemma Wheel.no_seven {ρ : Fin 7 → α} (w : Wheel O E Q Z (printRows ρ f7))
    (hi : Function.Injective ρ) : False := by
  have hdeg : ∀ i : Fin 7, deg E (ρ i) = 3 := by
    intro i
    apply w.full
    rw [verts_print,Folds.all]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let d : Dock α := ⟨O,E,Q,Z,ρ,w.toGlow,hi,w.base.sub,hdeg⟩
  exact d.notSecure w

lemma Figure.essential_f {ρ : Fin 7 → α} (w : Glow O E Q Z)
    (h : Figure O E (printRows ρ f7)) (hi : Function.Injective ρ)
    (hne : printRows ρ f7 ≠ E) : ¬ Guarded O E (printRows ρ f7) :=
  fun hg => Wheel.no_seven ⟨w,h,hg,hne⟩ hi

end Liu757


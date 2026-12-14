module

public import OPL.Liu757.WheelExclusion

@[expose] public section

/-!
# The only surviving case: two obstructions with precisely the marked row in common
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


attribute [local irreducible] f7 q8
structure Marina (O E Q : Family α) (Z : Finset α) (A B : Family α) : Prop extends Glow O E Q Z where
  first : Figure O E A
  second : Figure O E B ∨ GapCircuit (E ∩ O) B
  pair : CommonRow Z A B

lemma Figure.sharedOrGuarded (h : Figure O E A) (w : Glow O E Q Z) :
    (∃ B, Marina O E Q Z A B) ∨ Guarded O E A := by
  apply or_iff_not_imp_left.mpr
  intro hn x hx
  have hs : del E {x} ∩ O ⊆ E ∩ O := Finset.inter_subset_inter
    (del_subset ..) (Finset.Subset.refl O)
  refine ⟨w.piece.clean.mono (del_subset ..),fun _ hg => w.admiss.size _ (del_subset _ _ hg),
    w.lin.mono hs,f7_iff.mpr ?_,q8_iff.mpr ?_,?_⟩
  · intro φ hi hh
    have hr : Figure O E (printRows φ f7) := ⟨.inl ⟨φ,hi,rfl⟩,Finset.Subset.trans hh hs⟩
    refine hn ⟨_,w,h,.inl hr,h.common hr w ?_⟩
    intro ht
    have hsub : printRows φ f7 ⊆ del E {x} := Finset.Subset.trans hh Finset.inter_subset_left
    rw [←ht] at hsub
    exact not_del E x (verts_mono hsub hx)
  · exact fun φ hi hh => q8_iff.mp w.no_q8 φ hi (Finset.Subset.trans hh hs)
  by_contra hh
  obtain ⟨B,hb⟩ := extract_circuit hh
  refine hn ⟨B,w,h,.inr (hb.mono hs),(h.meet w (hb.mono hs)).resolve_left ?_⟩
  exact fun ht => not_del E x (verts_mono (ht.trans (hb.sub.trans Finset.inter_subset_left)) hx)

lemma Glow.marina (w : Glow O E Q Z) (hp : ∀ φ : Fin 7 → α, Function.Injective φ →
    embeds f7 φ (E ∩ O) → printRows φ f7 ≠ E) : ∃ A B, Marina O E Q Z A B := by
  obtain ⟨A,h⟩ := w.figure
  rcases h.sharedOrGuarded w with hh|hg
  · exact ⟨_,hh⟩
  rcases h.toAvatar with ⟨φ,hi,rfl⟩|⟨φ,hi,rfl⟩
  · exact (h.essential_f w hi (hp φ hi h.sub) hg).elim
  exact (q8_iff.mp w.no_q8 _ hi h.sub).elim

end Liu757


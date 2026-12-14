module

public import OPL.Liu757.RailRank

@[expose] public section

/-!
# An integer certificate for the exterior W witnesses
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


/-- An oriented amplifier: adjoining the rows costs one after the input pair.
No nonempty proper row family can fire for free. After both terminal pairs
are given, every proper subfamily still has nonnegative cost. -/
structure Jumper (B : Family α) (U V : Finset α) (D : Family α) : Prop where
  sub : D ⊆ B
  input : U ⊆ verts D
  out : V ⊆ verts D
  two : V.card = 2
  sep : Disjoint U V
  bill : (verts D \ U).card = D.card + 1
  proper : ∀ J ⊂ D, J.Nonempty → J.card < (verts J \ U).card
  split : ∀ J ⊂ D, J.card ≤ (verts J \ (U ∪ V)).card

def arena (I : Finset α) (D : Family α) : Finset α := I ∪ verts D

lemma SpanWitness.demand (h : SpanWitness B I D) (hf : F ⊆ B)
    (ht : ¬verts F ⊆ arena I D) :
    (F \ D).card < (verts F \ arena I D).card := by
  by_contra! hn
  exact ht ((verts_mono (h.engulf hf hn)).trans Finset.subset_union_right)

namespace Jumper
variable (h : Jumper B U V F)
include h

lemma locked (hs : SpanWitness B I D) (hu : U ⊆ arena I D)
    (hv : ¬ V ⊆ arena I D) :
    Disjoint F D ∧ verts F ∩ arena I D = U := by
  have hn : ¬ verts F ⊆ arena I D := fun hh => hv (h.out.trans hh)
  have ht := hs.demand h.sub hn
  have he : F ∩ D ⊂ F := by
    refine ⟨Finset.inter_subset_left,fun hh => hn ?_⟩
    exact (verts_mono (hh.trans Finset.inter_subset_right)).trans Finset.subset_union_right
  have hd : Disjoint F D := by
    by_contra hk
    have hl := h.proper _ he (Finset.not_disjoint_iff_nonempty_inter.mp hk)
    have hh : verts (F ∩ D) \ U ⊆ (verts F ∩ arena I D) \ U :=
      Finset.sdiff_subset_sdiff (Finset.subset_inter (verts_mono Finset.inter_subset_left)
        ((verts_mono Finset.inter_subset_right).trans Finset.subset_union_right)) (Finset.Subset.refl _)
    have hc := Finset.card_le_card hh
    have h₁ := Finset.card_sdiff_add_card_inter F D
    have h₂ := Finset.card_sdiff_add_card_inter (verts F) (arena I D)
    have h₃ := Finset.card_sdiff_add_card_eq_card h.input
    have h₄ := Finset.card_sdiff_add_card_eq_card (Finset.subset_inter h.input hu)
    have := h.bill
    omega
  have hh := Finset.card_sdiff_add_card_inter (verts F) (arena I D)
  have hc := Finset.card_sdiff_add_card_eq_card h.input
  rw [Finset.sdiff_eq_self_of_disjoint hd] at ht
  have := h.bill
  exact ⟨hd,(Finset.eq_of_subset_of_card_le (Finset.subset_inter h.input hu) (by omega)).symm⟩

lemma outer (hs : SpanWitness B I D) (hu : U ⊆ arena I D)
    (hv : ¬ V ⊆ arena I D) : Disjoint V (arena I D) := by
  have he := (h.locked hs hu hv).2
  exact Finset.disjoint_left.mpr fun i hi hi' => Finset.disjoint_left.mp h.sep
    (he ▸ Finset.mem_inter.mpr ⟨h.out hi,hi'⟩) hi

lemma spare : (verts F \ (U ∪ V)).card + 1 = F.card := by
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.union_subset h.input h.out)
  rw [Finset.card_union_of_disjoint h.sep,h.two] at hc
  have h₁ := Finset.card_sdiff_add_card_eq_card h.input
  have := h.bill
  omega

end Jumper
end Liu757

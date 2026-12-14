module

public import OPL.Liu757.TwinRacks

@[expose] public section

/-!
# Exclusion of six-hit alternatives throughout the shared-mark case
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


open Block
attribute [local irreducible] f7
lemma Glow.splitPotential (w : Glow O E Q Z) (ha : Figure O E A) (hb : Figure O E B)
    (hn : A ≠ B) : 11 ≤ (verts (A ∪ B)).card := by
  have hh := Finset.card_union_add_card_inter (verts A) (verts B)
  rw [(ha.common hb w hn).2] at hh
  rw [verts_union]
  have := ha.size
  have := hb.size
  have := w.triple
  omega

lemma Wide.onlyProng (h : Wide O E B F b v) (w : Glow O E Q Z) : ∃ g x, Prong E B F g x := by
  rcases h.lists.twinsOf with hn|⟨hw,i,j,hi,hj,ha,hb,hne⟩
  · exact h.prong hn
  let k := b.extendHub v
  have hki : Function.Injective k := h.hub_inj
  have real {t : Fin 7 → Option (Fin 9)} (ht : Function.Injective t)
      (hs : printRows t f7 ⊆ rack (F.image b.read) b.t) :
      Figure O E (printRows k (printRows t f7)) :=
    ⟨.inl ⟨k ∘ t,hki.comp ht,print_comp ..⟩, (Finset.image_subset_image hs).trans (h.rack_sub hw)⟩
  have hx := w.splitPotential (real hi ha) (real hj hb)
    (fun he => hne (Finset.image_injective (Finset.image_injective hki) he))
  have hu : verts (printRows k (printRows i f7) ∪ printRows k (printRows j f7)) ⊆
      Finset.univ.image k := by
    simp only [verts_union,verts_print]
    exact Finset.union_subset (Finset.image_subset_image (Finset.subset_univ _))
      (Finset.image_subset_image (Finset.subset_univ _))
  exact False.elim ((show ¬11 ≤ (Finset.univ : Finset (Option (Fin 9))).card by decide)
    ((hx.trans (Finset.card_le_card hu)).trans Finset.card_image_le))
end Liu757


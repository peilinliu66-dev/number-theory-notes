module

public import OPL.Liu757.Figure

@[expose] public section

/-!
# A circuit spanned by two obstructions has a cubic marked point
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma Figure.old_F (h : Figure O E A) (hl : IsL3 (E ∩ O)) (hc : A.card = 5)
    (he : e ∈ E ∩ O) (hs : e ⊆ verts A) : e ∈ A := by
  rcases h.toAvatar with ⟨φ,hi,rfl⟩|⟨φ,hi,rfl⟩
  · have hn : ∀ s ∈ (verts f7).powersetCard 3,
        ∃ g ∈ f7, 2 ≤ (s ∩ g).card := by decide +kernel
    rw [verts_print] at hs
    obtain ⟨s,hsub,rfl⟩ := name_pre hs
    have hc' := hl.card3 _ he
    rw [Finset.card_image_of_injective _ hi] at hc'
    obtain ⟨g,hg,hs⟩ := hn s (Finset.mem_powersetCard.mpr ⟨hsub,hc'⟩)
    have ho := Finset.mem_image_of_mem (Finset.image φ) hg
    by_contra ha
    have ht := hl.linear _ he _ (h.sub ho) (fun heq => ha (heq.symm ▸ ho))
    have hm : (s ∩ g).image φ ⊆ s.image φ ∩ g.image φ :=
      Finset.subset_inter (Finset.image_subset_image Finset.inter_subset_left)
        (Finset.image_subset_image Finset.inter_subset_right)
    have hb := Finset.card_le_card hm
    rw [Finset.card_image_of_injective _ hi] at hb
    omega
  rw [print_card hi] at hc
  exact False.elim ((by decide : q8.card ≠ 5) hc)

lemma Figure.rail (h : Figure O E A) (w : Glow O E Q Z) (hr : CommonRow Z A B)
    (hB : B ⊆ E) (hd : ∀ x ∈ Z, 2 ≤ deg B x) :
    (∀ x ∈ Z, deg A x = 2) ∧ A.card = 5 ∧ 4 ≤ (Inc A Z).card := by
  have ht : ∀ x ∈ Z, deg A x = 2 := by
    intro x hx
    have hh := deg_add_inter A B x
    rw [hr.1,deg_single,if_pos hx] at hh
    have := (deg_subset (Finset.union_subset h.inside hB) x).trans
      (w.small (subset_verts w.mark hx) (w.cover hx))
    have := h.degree (subset_verts (h.mark w) hx)
    have := hd _ hx
    omega
  exact ⟨ht,h.toAvatar.rail (h.mark w) ht⟩

structure Feud (O E Q : Family α) (Z : Finset α) (A B : Family α) : Prop extends Glow O E Q Z where
  left : Figure O E A
  right : Figure O E B
  ne : A ≠ B
  circ : GapCircuit (E ∩ O) (A ∪ B)

namespace Feud
variable (h : Feud O E Q Z A B)
include h

lemma flip : Feud O E Q Z B A :=
  ⟨h.toGlow,h.right,h.left,h.ne.symm,Finset.union_comm A B ▸ h.circ⟩

lemma exact : (verts (A ∪ B)).card = (A ∪ B).card + 1 :=
  h.circ.low.antisymm (h.gap h.circ.sub h.circ.ne)

lemma union_in : A ∪ B ⊆ E := Finset.union_subset h.left.inside h.right.inside

lemma visible : ∃ x ∈ Z, 3 ≤ deg (A ∪ B) x := by
  by_contra! ht
  have ha := h.left.mark h.toGlow
  have hb := h.right.mark h.toGlow
  have hlo : ∀ x ∈ Z, deg A x = 2 := fun x hx => by
    have := h.left.degree (subset_verts ha hx)
    have := ht x hx
    have := deg_subset (show A ⊆ A ∪ B from Finset.subset_union_left) x
    omega
  obtain ⟨ca,cd⟩ := h.left.toAvatar.rail ha hlo
  have cb := (h.right.toAvatar.rail hb (fun x hx => by
    have := ht x hx
    have := deg_subset (show B ⊆ A ∪ B from Finset.subset_union_right) x
    have := h.right.degree (subset_verts hb hx)
    omega)).1
  have hs : Inc A Z ⊆ A ∩ B := by
    intro e he
    obtain ⟨he,hn⟩ := mem_inc.mp he
    obtain ⟨x,hx,hz⟩ := Finset.not_disjoint_iff.mp hn
    refine Finset.mem_inter.mpr ⟨he,?_⟩
    by_contra hn
    have hm := h.right.degree (subset_verts hb hz)
    have hg := deg_split (show B ⊆ A ∪ B from Finset.subset_union_right) x
    have hk := deg_pos (subset_verts (Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_left B he,hn⟩) hx)
    have := ht x hz
    omega
  have hi := Finset.card_le_card hs
  have hu := Finset.card_union_add_card_inter A B
  have hv := h.exact
  have hs' := h.left.size
  have hav : verts A = verts (A ∪ B) :=
    Finset.eq_of_subset_of_card_le (verts_mono Finset.subset_union_left) (by omega)
  apply h.ne.symm (h.left.no_nesting h.right ?_)
  intro e he
  apply h.left.old_F h.lin ca (h.right.sub he)
  rw [hav]
  exact subset_verts (Finset.mem_union_right A he)

lemma captive (g : Figure O E D) : D ⊆ A ∪ B := by
  rcases g.meet h.toGlow h.circ with hs|hs
  · exact hs
  obtain ⟨x,hx,hd⟩ := h.visible
  have hk := deg_add_inter D (A ∪ B) x
  rw [hs.1,deg_single,if_pos hx] at hk
  have := (deg_subset (Finset.union_subset g.inside h.union_in) x).trans
    (h.small (subset_verts h.mark hx) (h.cover hx))
  have := g.degree (subset_verts (g.mark h.toGlow) hx)
  omega

end Feud
end Liu757

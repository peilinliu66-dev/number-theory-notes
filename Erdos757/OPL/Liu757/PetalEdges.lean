module

public import OPL.Liu757.Petal

@[expose] public section

/-!
# Distinct witnesses have disjoint outside supports and disjoint old rows
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace Fleet
variable (p : Fleet α)
open Dock
attribute [local irreducible] f7


variable {C : Family α} {n : Fin 7}


namespace Petal
variable {p : Fleet α} (h : p.Petal f D)
include h


lemma proper (hs : J ⊂ D) (hn : J.Nonempty) : J.card < (verts J \ p.tips).card := by
  have he : f ∉ J := fun hh => h.absent (hs.1 hh)
  have ha : insert f J ⊂ insert f D := by
    refine ⟨Finset.insert_subset_insert _ hs.1,fun hh => hs.2 ?_⟩
    intro g hg
    exact (Finset.mem_insert.mp (hh (Finset.mem_insert_of_mem hg))).resolve_left
      (fun h' => h.absent (h' ▸ hg))
  have h2 := Finset.card_pos.mpr hn
  have hc := h.shape.proper ha (by rw [Finset.card_insert_of_notMem he];omega)
  have ht : verts (insert f J) ⊆ f ∪ (verts J \ p.tips) := by
    rw [show verts (insert f J) = f ∪ verts J by simp [verts,Finset.biUnion_insert]]
    apply Finset.union_subset Finset.subset_union_left
    intro i hi
    by_cases hx : i ∈ p.tips
    · exact Finset.mem_union_left _ (h.tight.2 ▸ Finset.mem_inter.mpr ⟨verts_mono hs.1 hi,hx⟩)
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,hx⟩)
  rw [Finset.card_insert_of_notMem he] at hc
  have hh := (Finset.card_le_card ht).trans (Finset.card_union_le ..)
  have := h.size
  omega

lemma disj (b : p.Petal g F) (hne : f ≠ g) :
    Disjoint D F ∧ Disjoint (verts D \ p.tips) (verts F \ p.tips) := by
  let R := verts D \ p.tips
  let S := verts F \ p.tips
  have hj : (R ∩ S).card ≤ (D ∩ F).card := by
    have h1 := p.depth (Finset.union_subset h.orig b.orig)
    have h2 : verts (D ∪ F) \ p.tips = R ∪ S := by
      rw [verts_union];ext; simp [R,S];tauto
    rw [h2] at h1
    have h3 : R.card = D.card := h.tight.1
    have h4 : S.card = F.card := b.tight.1
    have := Finset.card_union_add_card_inter R S
    have := Finset.card_union_add_card_inter D F
    omega
  have hd : Disjoint D F := by
    by_contra hn
    have hh : D ∩ F ⊂ D := by
      refine ⟨Finset.inter_subset_left,fun hs => hne ?_⟩
      have hfg : f ⊆ g := by
        rw [←b.tight.2]
        exact Finset.subset_inter (h.used.trans (verts_mono (hs.trans Finset.inter_subset_right))) h.sub
      exact Finset.eq_of_subset_of_card_le hfg (by rw [b.size,h.size])
    have hc := h.proper hh (Finset.not_disjoint_iff_nonempty_inter.mp hn)
    have hs : verts (D ∩ F) \ p.tips ⊆ R ∩ S := Finset.subset_inter
      (Finset.sdiff_subset_sdiff (verts_mono Finset.inter_subset_left) (Finset.Subset.refl _))
      (Finset.sdiff_subset_sdiff (verts_mono Finset.inter_subset_right) (Finset.Subset.refl _))
    exact hc.not_ge ((Finset.card_le_card hs).trans hj)
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd,Finset.card_empty] at hj
  exact ⟨hd,Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by change (R ∩ S).card = 0;omega))⟩
end Petal

end Fleet
end Liu757


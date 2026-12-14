module

public import OPL.Liu757.RailTight

@[expose] public section

/-!
# No symbolic field needed: two successive W certificates determine their middle pair
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Jumper
variable (h : Jumper B U V F)
include h

lemma crossing (hr : Jumper B V U F) (hs : SpanWitness B I D)
    (ht : SpanWitness B T K) (hu : U ⊆ arena I D) (hv : V ⊆ T) (hn : ¬ V ⊆ arena I D)
    (hc : railRank B T = 2) (hi : 2 < railRank B (U ∪ V)) :
    Disjoint F D ∧ Disjoint F K ∧ verts F ∩ arena I D = U ∧
      verts F ∩ arena T K = V ∧ verts F \ (arena I D ∪ arena T K) = verts F \ (U ∪ V) := by
  have hno : ¬ U ⊆ arena T K := fun hh => (not_lt_of_ge
    ((rail_mono B (Finset.union_subset hh (hv.trans Finset.subset_union_left))).trans
      (ht.small.trans_eq hc))) hi
  obtain ⟨h₁,h₂⟩ := h.locked hs hu hn
  obtain ⟨h₃,h₄⟩ := hr.locked ht (hv.trans Finset.subset_union_left) hno
  refine ⟨h₁,h₃,h₂,h₄,?_⟩
  ext j
  rw [←h₂,←h₄]
  simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]
  tauto

lemma net (hg : Jumper B W T G) (hs : SpanWitness B I D)
    (ht : SpanWitness B (V ∪ T) K)
    (hu : verts F ∩ arena I D = U) (hw : verts G ∩ arena I D = W)
    (he : verts F \ (arena I D ∪ arena (V ∪ T) K) = verts F \ (U ∪ V))
    (he' : verts G \ (arena I D ∪ arena (V ∪ T) K) = verts G \ (W ∪ T))
    (hne : U ≠ W) :
    ((verts F ∪ verts G) \ (arena I D ∪ arena (V ∪ T) K)).card + 2 ≤ (F ∪ G).card := by
  have hne' : F ≠ G := by rintro rfl;exact hne (hu.symm.trans hw)
  have H : F ∩ G ⊂ F ∨ F ∩ G ⊂ G := by
    by_cases hh : F ⊆ F ∩ G
    · exact Or.inr ⟨Finset.inter_subset_right,
        fun hi => hne' (Finset.Subset.antisymm (hh.trans Finset.inter_subset_right)
          (hi.trans Finset.inter_subset_left))⟩
    exact Or.inl ⟨Finset.inter_subset_left,hh⟩
  let X := arena I D ∪ arena (V ∪ T) K
  have hsub : verts (F ∩ G) \ X ⊆ (verts F \ X) ∩ (verts G \ X) :=
    Finset.subset_inter
      (Finset.sdiff_subset_sdiff (verts_mono Finset.inter_subset_left) (Finset.Subset.refl _))
      (Finset.sdiff_subset_sdiff (verts_mono Finset.inter_subset_right) (Finset.Subset.refl _))
  have hsmall : (F ∩ G).card ≤ (verts (F ∩ G) \ X).card := by
    rcases H with hh|hh
    · refine (h.split _ hh).trans (Finset.card_le_card ?_)
      intro j hj
      obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
      exact Finset.mem_sdiff.mpr ⟨hj,(Finset.mem_sdiff.mp
        (he.symm ▸ (Finset.mem_sdiff.mpr ⟨verts_mono Finset.inter_subset_left hj,hn⟩ :
          j ∈ verts F \ (U ∪ V)) : j ∈ verts F \ X)).2⟩
    refine (hg.split _ hh).trans (Finset.card_le_card ?_)
    intro j hj
    obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
    exact Finset.mem_sdiff.mpr ⟨hj,(Finset.mem_sdiff.mp
      (he'.symm ▸ (Finset.mem_sdiff.mpr ⟨verts_mono Finset.inter_subset_right hj,hn⟩ :
        j ∈ verts G \ (W ∪ T)) : j ∈ verts G \ X)).2⟩
  have hsat := hsmall.trans (Finset.card_le_card hsub)
  have h₁ : (verts F \ X).card + 1 = F.card := by unfold X;rw [he];exact h.spare
  have h₂ : (verts G \ X).card + 1 = G.card := by unfold X;rw [he'];exact hg.spare
  have h₃ := Finset.card_union_add_card_inter F G
  have h₄ := Finset.card_union_add_card_inter (verts F \ X) (verts G \ X)
  have heq : (verts F ∪ verts G) \ X = (verts F \ X) ∪ (verts G \ X) := by
    ext j;simp only [Finset.mem_sdiff,Finset.mem_union];tauto
  change ((verts F ∪ verts G) \ X).card + 2 ≤ _
  rw [heq]
  omega

end Jumper
end Liu757

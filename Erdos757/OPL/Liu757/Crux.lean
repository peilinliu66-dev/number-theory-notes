module

public import OPL.Liu757.ClaspBill

@[expose] public section

/-!
# Pricing all components but the one bearing the pair
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


structure Crux (O E : Family α) (e f U : Finset α) (B : Family α) (P : Collection α) : Prop
    extends Clasp O E e f U where
  reduce : Reduces (clasp E e f U) P
  member : B ∈ P
  paid : U ∈ B

namespace Crux
variable (h : Crux O E e f U B P)
include h

lemma small : B ⊆ clasp E e f U := (sub_total h.member).trans h.reduce.sub
lemma base : Piece B := h.reduce.piece _ h.member
lemma clean : Clean (total (P.erase B)) :=
  (h.reduce.toPacking.mono (Finset.erase_subset ..)).clean
lemma split : total P = B ∪ total (P.erase B) := by
  simpa only [Finset.insert_erase h.member] using total_insert B (P.erase B)
lemma sep : Disjoint (verts B) (verts (total (P.erase B))) := by
  rw [total_verts,Finset.disjoint_biUnion_right]
  intro D hd
  obtain ⟨hn,hd⟩ := Finset.mem_erase.mp hd
  exact h.reduce.disj h.member hd hn.symm
lemma inside : Inside E (P.erase B) := by
  intro D hd
  obtain ⟨hn,hd⟩ := Finset.mem_erase.mp hd
  have hi : D ⊆ E \ {e,f} := by
    intro I hI
    refine h.tail (h.reduce.sub (sub_total hd hI)) ?_
    rintro rfl
    obtain ⟨u,hu⟩ := h.base.clean _ h.paid
    exact Finset.disjoint_left.mp (h.reduce.disj hd h.member hn)
      (subset_verts hI hu) (subset_verts h.paid hu)
  refine (Finset.ssubset_iff_of_subset (hi.trans Finset.sdiff_subset)).mpr
    ⟨e,h.mark,fun hh => (Finset.mem_sdiff.mp (hi hh)).2 (by simp)⟩

lemma budget : norm E O (total (P.erase B)) (verts (total (P.erase B))) ≤
    ((clasp E e f U \ total P).card : ℤ) := by
  rcases (P.erase B).eq_empty_or_nonempty with hh|hn
  · rw [hh,total_empty,norm_empty];omega
  have hs : links E (P.erase B) ⊆ (clasp E e f U \ total P) ∪ {e,f} := by
    intro I hi
    obtain ⟨hi,hi',hd⟩ := mem_links.mp
      (h.reduce.toPacking.links_mono (Finset.erase_subset B P) hi)
    by_cases he : I ∈ ({e,f}:Family α)
    · exact Finset.mem_union_right _ he
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,he⟩),hi'⟩)
  have hu := (Finset.card_le_card hs).trans (Finset.card_union_le ..)
  rw [Finset.card_pair h.diff] at hu
  have hp := h.reduce.toPacking.mono (Finset.erase_subset B P)
  have hz := (hp.merged_layout h.inside O).le.trans_eq h.risk.zero
  have hk := hp.norm_charge h.inside h.risk.piece
    (fun D hd => h.risk.toChallenge.sub (h.inside _ hd) (hp.piece _ hd)) hn
  have := Finset.card_pos.mpr hn
  omega

lemma lower : 2 * (fee O f : ℤ) - 2 ≤ norm E O B (verts B) := by
  have hh := h.toClasp.lower h.reduce
  have hm : norm E O (total P) (verts (total P)) =
      norm E O B (verts B) + norm E O (total (P.erase B)) (verts (total (P.erase B))) := by
    rw [h.split,verts_union,norm_add O E h.base.clean h.clean h.sep
      (Finset.Subset.refl _) (Finset.Subset.refl _)]
  have := h.budget
  omega

end Crux
end Liu757

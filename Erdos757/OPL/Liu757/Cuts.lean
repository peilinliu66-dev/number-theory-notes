module

public import OPL.Liu757.PieceBound

@[expose] public section

/-!
# Separations in a critical family
Liu, §2.1. A saving on one side of a putative one-vertex
separation would give both equality in the disjoint lower bound
and a prescribed minimum on that side. Reversing the separation
would then strictly improve the joint cover.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {E F G : Family α} {e : Finset α} {x y : α}

lemma Available.overlap (hF : Available F x) (hG : Available G x) :
    τ (F ∪ G) < τ F + τ G := by
  obtain ⟨A,hA,hx⟩ := hF
  obtain ⟨B,hB,hy⟩ := hG
  have h := tau_le (hA.1.union hB.1)
  have hcard := Finset.card_union_add_card_inter A B
  have hi := Finset.card_pos.mpr (show (A ∩ B).Nonempty from
    ⟨x,Finset.mem_inter.mpr ⟨hx,hy⟩⟩)
  rw [hA.2,hB.2] at hcard
  omega

lemma Piece.single_cut_side (h : Piece (F ∪ G)) (hd : Disjoint F G)
    (hu : x ∈ verts F) (hs : verts F ∩ verts G ⊆ {x}) :
    Available F x ∧ τ (F ∪ G) = τ F + τ G := by
  obtain ⟨e,he,hxe⟩ := mem_verts.mp hu
  obtain ⟨T,hT,hcard,havoid⟩ := h.crit.saving h.clean (Finset.mem_union_left G he)
  have hxt : x ∉ T := fun hx => Finset.disjoint_left.mp havoid hx hxe
  let A := T ∩ verts F
  let B := T ∩ verts G
  have hf : IsTransversal F (insert x A) := by
    intro f hfe
    by_cases hf : f = e
    · subst f
      exact ⟨x,Finset.mem_inter.mpr ⟨hxe,Finset.mem_insert_self ..⟩⟩
    obtain ⟨y,hy⟩ := hT.1 f (Finset.mem_erase.mpr ⟨hf, Finset.mem_union_left G hfe⟩)
    obtain ⟨hyf,hyt⟩ := Finset.mem_inter.mp hy
    exact ⟨y,Finset.mem_inter.mpr ⟨hyf,Finset.mem_insert_of_mem
      (Finset.mem_inter.mpr ⟨hyt,subset_verts hfe hyf⟩)⟩⟩
  have hg : IsTransversal G B := by
    apply IsTransversal.inter_verts
    apply hT.1.mono
    intro f hf
    exact Finset.mem_erase.mpr ⟨fun eq => Finset.disjoint_left.mp hd (eq ▸ he) hf,
      Finset.mem_union_right F hf⟩
  have hab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro y hya hyb
    obtain ⟨hyt,hyf⟩ := Finset.mem_inter.mp hya
    have hyx := Finset.mem_singleton.mp
      (hs (Finset.mem_inter.mpr ⟨hyf,(Finset.mem_inter.mp hyb).2⟩))
    exact hxt (hyx ▸ hyt)
  have habc : A.card + B.card ≤ T.card := by
    rw [← Finset.card_union_of_disjoint hab]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hf' := tau_le hf
  have hg' := tau_le hg
  have ha := Finset.card_insert_le x A
  have hfg := tau_union_le (h.clean.mono Finset.subset_union_left)
    (h.clean.mono Finset.subset_union_right)
  exact ⟨⟨_,⟨hf,by omega⟩,Finset.mem_insert_self ..⟩,by omega⟩

theorem Piece.two_cut (h : Piece (F ∪ G)) (hd : Disjoint F G)
    (hF : F.Nonempty) (hG : G.Nonempty) : 2 ≤ (verts F ∩ verts G).card := by
  have hmeet := h.joined F Finset.subset_union_left hF
  rw [Finset.union_sdiff_cancel_left hd] at hmeet
  obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp (hmeet hG)
  by_contra! hlt
  have hk := Finset.card_le_one.mp (show (verts F ∩ verts G).card ≤ 1 by omega)
  have hsub : verts F ∩ verts G ⊆ {x} := fun y h1 => Finset.mem_singleton.mpr
    (hk y h1 x (Finset.mem_inter.mpr ⟨hx,hy⟩))
  obtain ⟨ha,heq⟩ := h.single_cut_side hd hx hsub
  rw [Finset.union_comm] at h
  rw [Finset.inter_comm] at hsub
  exact (ha.overlap (h.single_cut_side hd.symm hy hsub).1).ne heq

theorem Piece.ports (h : Piece E) (he : e ∈ E) (hm : 1 < E.card) :
    2 ≤ (e ∩ verts (E.erase e)).card := by
  have hne : (E.erase e).Nonempty := Finset.card_pos.mp (by
    have hk := Finset.card_erase_add_one he
    omega)
  have heq : {e} ∪ E.erase e = E := by simp [he]
  have h' : Piece ({e} ∪ E.erase e) := heq.symm ▸ h
  have hd : Disjoint ({e} : Family α) (E.erase e) := by simp
  simpa [verts] using h'.two_cut hd (Finset.singleton_nonempty e) hne

theorem Piece.size_two (h : Piece E) (he : e ∈ E) (hm : 1 < E.card) :
    2 ≤ e.card :=
  (h.ports he hm).trans (Finset.card_le_card Finset.inter_subset_left)

theorem Piece.no_nesting (h : Piece E) {f : Finset α} (he : e ∈ E) (hf : f ∈ E)
    (hsub : e ⊆ f) : e = f := by
  by_contra hne
  obtain ⟨T,hT,_,hd⟩ := h.crit.saving h.clean hf
  obtain ⟨x,hx⟩ := hT.1 e (Finset.mem_erase.mpr ⟨hne,he⟩)
  exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hx).2 (hsub (Finset.mem_inter.mp hx).1)

end Liu757

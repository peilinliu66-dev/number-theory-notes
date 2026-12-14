module

public import OPL.Liu757.Surcharge

@[expose] public section

/-!
# The surviving pair has an admissible, unaffordable extension
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Crux

variable (h : Crux O E e f U B P)
include h


lemma ordinary : f ∈ O := by
  by_contra hn
  have hh := fee_mark h.triple hn
  have := h.intact.1
  omega

lemma old_rows : B.erase U ⊆ E \ {e,f} := by
  intro I hi
  obtain ⟨hn,hi⟩ := Finset.mem_erase.mp hi
  exact h.tail (h.small hi) hn

lemma grow_sub : grow B U f ⊂ E := by
  refine (Finset.ssubset_iff_of_subset (Finset.insert_subset h.old
    (h.old_rows.trans Finset.sdiff_subset))).mpr ⟨e,h.mark,?_⟩
  intro he
  have hi := (Finset.mem_insert.mp he).resolve_left h.diff
  exact (Finset.mem_sdiff.mp (h.old_rows hi)).2 (by simp)

lemma thin (ht : Shoot B U f x) :
    (pos (E \ grow B U f) (verts B)).card ≤ 2 := by
  have hs := pos_diff h.grow_sub.1 (verts B)
  have hp := h.intact.2.2
  have he := pos_add_edges (verts B) (show Disjoint ({U} : Family α) (B.erase U) by simp)
  rw [Finset.singleton_union,Finset.insert_erase h.paid,pos_left (E:={U}),Finset.sum_singleton,
    Finset.inter_eq_left.mpr (subset_verts h.paid)] at he
  have hf := pos_add_edges (verts B) (show Disjoint ({f} : Family α) (B.erase U) by simp [ht.apart])
  rw [Finset.singleton_union,pos_left (E:={f}),Finset.sum_singleton,h.collar] at hf
  unfold grow at hs ⊢
  omega

lemma dead (ht : Shoot B U f x) : L O (grow B U f) ≤ 1 := by
  have hs : verts (layout O (grow B U f)) ⊆ verts B := by
    intro u hu
    obtain ⟨I,hh,hu⟩ := mem_verts.mp hu
    have hi := (chosen_scored hh).1
    have hv := hi.sub hu
    rw [ht.room] at hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · have hh := (hi.high hu).trans (deg_subset Finset.inter_subset_left _)
      have hm := pendant_iff.mp (show ∃ W, Pendant (grow B U f) W _ from ⟨_,ht.endpt⟩)
      omega
    exact hv
  have hp := (Finset.card_le_card (pos_mono (Finset.Subset.refl _) hs)).trans (h.thin ht)
  have he := h.sharp.compressed_pay h.grow_sub.1
  unfold compressed at he
  omega

lemma impossible : False := by
  obtain ⟨x,ht⟩ := h.toShoot
  have hg := h.risk.toChallenge.sub h.grow_sub ht.piece
  have hk := ht.exact h.ordinary O (fun _ _ => Iff.rfl)
  rw [h.intact.2.1] at hk
  rcases hg.bound with hh|⟨_,_,hh⟩
  · have := h.dead ht
    unfold Liu757.excess at hh
    omega
  exact ht.endpt.fails (by rw [ht.three];decide) hh

end Crux

lemma Clasp.impossible (h : Clasp O E e f U) : False := by
  obtain ⟨P,hp⟩ := h.admiss.clean.reduce
  obtain ⟨B,hb,hu⟩ := mem_total.mp (h.need hp)
  exact Crux.impossible (show Crux O E e f U B P from ⟨h,hp,hb,hu⟩)

end Liu757

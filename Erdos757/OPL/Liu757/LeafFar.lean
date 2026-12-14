module

public import OPL.Liu757.LeafWhole

@[expose] public section

/-!
# How the two lost positions force a single intact second frame
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a b : Frame α} {u v i l : α}


namespace Leaf

variable (h : Leaf O E a e f x y z)
include h


lemma value : pot O (brush E a e f x y z) = 2 := by
  have hk := pot_sub O h.sub
  have hi : E \ brush E a e f x y z ⊆ E ∩ O := by
    rw [h.diff]
    exact (Finset.erase_subset ..).trans h.ha
  have hh := Finset.card_sdiff_add_card_eq_card (verts_mono h.sub)
  rw [h.risk.admiss.bill_ordinary hi,h.five,h.size,h.tau,h.whole.2.1] at hk
  have := h.whole.2.2
  omega

lemma other_pos (V : Finset α) :
    (pos (E \ brush E a e f x y z) V).card ≤ (pos a.rows V).card := by
  rw [h.diff]
  exact Finset.card_le_card (pos_mono (Finset.erase_subset ..) (Finset.Subset.refl _))

lemma ground_score : L O (brush E a e f x y z) ≤ 2 := by
  let M := brush E a e f x y z
  have ht := h.amend.transfer (Finset.Subset.refl M)
  have hm := layout_change (chosen O M).1 ht.support ht.degrees
  have hi := ((chosen O M).1.lift (Finset.inter_subset_inter h.sub
    (Finset.Subset.refl O))).le.trans_eq h.risk.zero
  have hh := pos_diff h.sub (verts M \ a.int)
  have hk := (h.other_pos (verts M \ a.int)).trans (a.two_pos Finset.sdiff_disjoint.symm)
  change score M (layout O M) ≤ 2
  change (pos (E \ M) (verts M \ a.int)).card + (pos M (verts M \ a.int)).card =
    (pos E (verts M \ a.int)).card at hh
  change (pos (E \ M) (verts M \ a.int)).card ≤ 2 at hk
  omega

end Leaf

structure Far (O E : Family α) (a b : Frame α) (e f : Finset α) (x y z : α) : Prop
    extends Leaf O E a e f x y z where
  second : b.On O (brush E a e f x y z)
  intact : credit (brush E a e f x y z) b.int = 2
  remainder : Piece (del (brush E a e f x y z) b.int)

lemma Leaf.far (h : Leaf O E a e f x y z) : ∃ b, Far O E a b e f x y z := by
  have hg := h.risk.toChallenge.sub h.proper h.whole.1
  have he := hg.bound.resolve_right (fun hh =>
    h.incompatible (Finset.Subset.refl _) h.crossbar hh.2.2)
  have hs := h.ground_score
  have hp := h.value
  have hx : excess O (brush E a e f x y z) = 2 := by unfold excess at *; omega
  have hl : 0 < L O (brush E a e f x y z) := by unfold excess at *;omega
  obtain ⟨I,hi⟩ := live_iff.mp hl
  obtain ⟨b,hb,rfl⟩ := hi.1.frame
  exact ⟨b,h,hb,(hg.tight hx hl |>.intact _ hi).2,(hg.tight hx hl |>.removal _ hi).1⟩

namespace Far

variable (h : Far O E a b e f x y z)
include h

lemma apart : Disjoint b.int a.int := h.avoid h.second (Finset.Subset.refl _)
lemma lifted : b.On O E :=
  h.second.trans (Finset.inter_subset_inter h.sub (Finset.Subset.refl O))

lemma reaches : a.ext ⊆ b.int := by
  intro u hu
  by_contra hn
  have hh := (h.other_pos b.int).trans (a.one_pos h.apart.symm hu hn)
  have hp := pos_diff h.sub b.int
  have hk := h.risk.full h.lifted.fits
  have hi := h.intact
  unfold credit at hi
  omega

lemma kept : {z,x,y} ∈ del (brush E a e f x y z) b.int :=
  mem_del.mpr ⟨h.crossbar,h.apart.symm.mono_left h.shelf⟩

lemma cut : Inc (brush E a e f x y z) b.int = b.rows := h.second.intact h.intact

lemma tau : τ (del (brush E a e f x y z) b.int) + 1 = τ (del E a.int) := by
  have hh := h.second.drop (by rw [h.intact];decide) h.whole.1
  have := h.size
  omega

end Far

end Liu757

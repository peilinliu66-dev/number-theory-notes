module

public import OPL.Liu757.Berth

@[expose] public section

/-!
# Three tips plus the two central pairs span all four endpoint directions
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


namespace Berth
variable {p : Fleet α} (h : p.Berth f)
include h


lemma wOverlap : ∃ i ∈ f, i ∈ p.W := by
  by_contra! hn
  have hs : f ⊆ p.Z := fun _ hi => (Finset.mem_union.mp (h.sub hi)).resolve_left (hn _ hi)
  have := Finset.card_le_card hs
  rw [h.size,p.ring.t5] at this;omega

lemma zOverlap : ∃ i ∈ f, i ∈ p.Z := by
  by_contra! hn
  have hs : f ⊆ p.W := fun _ hi => (Finset.mem_union.mp (h.sub hi)).resolve_right (hn _ hi)
  have := Finset.card_le_card hs
  rw [h.size,p.ring.t2] at this;omega

lemma spill {L : Finset α} : 4 ≤ railRank p.d.board (p.T ∪ p.I ∪ L ∪ f) := by
  obtain ⟨D,hd⟩ := rail_exists p.d.board (p.T ∪ p.I ∪ L ∪ f)
  let I₀ := arena (p.T ∪ p.I ∪ L ∪ f) D
  have ht : p.T ⊆ I₀ :=
    ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left
  have hi : p.I ⊆ I₀ :=
    ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left
  have hf : f ⊆ I₀ := Finset.subset_union_right.trans Finset.subset_union_left
  obtain ⟨F,_,hF⟩ := p.ring.w2.jump p.pick.j2
  obtain ⟨G,hG,_⟩ := p.ring.w4.jump p.pick.j4
  obtain ⟨i,hi',hw⟩ := h.wOverlap
  obtain ⟨j,hj',hz⟩ := h.zOverlap
  have hW : p.W ⊆ I₀ := by
    by_contra hn
    have hx := (hF.locked hd ht hn).2
    exact Finset.disjoint_left.mp p.ring.d2 hw (hx ▸ Finset.mem_inter.mpr ⟨hF.out hw,hf hi'⟩)
  have hZ : p.Z ⊆ I₀ := by
    by_contra hn
    have hx := (hG.locked hd hi hn).2
    exact Finset.disjoint_right.mp p.ring.d4 hz (hx ▸ Finset.mem_inter.mpr ⟨hG.out hz,hf hj'⟩)
  exact p.ring.step.step.four.trans ((rail_mono p.d.board
    (Finset.union_subset (Finset.union_subset (Finset.union_subset hW ht) hi) hZ)).trans hd.small)

lemma capable (hq : InQ (insert f p.d.board)) (he : e = p.left ∨ e = p.right) :
    InQ (p.dye e (insert f p.d.board)) := by
  have hd : Disjoint (verts (insert f p.d.board)) (verts p.d.core) := by
    have hh : verts (insert f p.d.board) = f ∪ verts p.d.board := by simp only [verts,Finset.biUnion_insert,id_eq]
    rw [hh]
    exact Finset.disjoint_union_left.mpr ⟨h.off,p.initial.ordinary⟩
  apply p.narrowed he hd hq h.linear
  intro L _
  exact addRow_rank (p.pick.j3.trans_le (rail_mono _ Finset.subset_union_left)) h.spill

lemma canAdd (hf : F7Free (insert f p.d.board)) (hq : Q8Free (insert f p.d.board)) :
    InQ (insert f p.d.board) :=
  ⟨h.linear.mono Finset.subset_union_right,hf,hq,fun _ => addRow_gap p.ring.ok h.width⟩
end Berth

end Fleet
end Liu757


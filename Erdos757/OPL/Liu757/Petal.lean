module

public import OPL.Liu757.RimWoven

@[expose] public section

/-!
# A forbidden added triple yields a rigid petal with no free exterior space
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


structure Petal (f : Finset α) (D : Family α) : Prop extends p.Berth f where
  orig : D ⊆ p.d.board
  shape : Avatar (insert f D)

lemma coveredBy (hd : p.Berth f) (he : ¬InQ (insert f p.d.board)) :
    ∃ D, p.Petal f D := by
  have hh : ∃ A ⊆ insert f p.d.board, Avatar A := by
    by_contra! hn
    apply he
    apply hd.canAdd
    · exact f7_iff.mpr (fun g hi hs => hn _ hs (.inl ⟨g,hi,rfl⟩))
    exact q8_iff.mpr (fun g hi hs => hn _ hs (.inr ⟨g,hi,rfl⟩))
  obtain ⟨A,ha,hx⟩ := hh
  have hf : f ∈ A := by
    by_contra hn
    have hs : A ⊆ p.d.board := fun _ h => (Finset.mem_insert.mp (ha h)).resolve_left (fun he => hn (he ▸ h))
    rcases hx with ⟨g,hi,rfl⟩|⟨g,hi,rfl⟩
    · exact f7_iff.mp p.ring.ok.f7 g hi hs
    exact q8_iff.mp p.ring.ok.q8 g hi hs
  refine ⟨A.erase f,hd,?_,?_⟩
  · exact fun _ h => (Finset.mem_insert.mp (ha (Finset.mem_of_mem_erase h))).resolve_left (Finset.mem_erase.mp h).1
  rwa [Finset.insert_erase hf]

lemma depth (hs : D ⊆ p.d.board) : D.card ≤ (verts D \ p.tips).card := by
  have ho := (show 4 ≤ railRank p.d.board p.tips from p.pick.h4).trans (rail_le hs _)
  have hx := Finset.card_union_add_card_inter (verts D) p.tips
  have := Finset.card_sdiff_add_card_inter (verts D) p.tips
  rw [rankBill, Finset.union_comm] at ho
  have := p.top3
  omega

namespace Petal
variable {p : Fleet α} (h : p.Petal f D)
include h

lemma absent : f ∉ D := fun hg => h.clear (Finset.mem_inter.mp (h.orig hg)).1

lemma twice (hi : i ∈ f) : deg (insert f D) i = 1 + deg D i := by
  have hn := deg_union (show Disjoint ({f} : Family α) D by simp [h.absent]) i
  rwa [Finset.singleton_union,deg_single,if_pos hi] at hn

lemma used : f ⊆ verts D := by
  intro i hi
  have hc := (h.shape.degree (subset_verts (Finset.mem_insert_self ..) hi)).1
  rw [h.twice hi] at hc
  obtain ⟨g,hg⟩ := Finset.card_pos.mp (show 0 < deg D i by omega)
  exact subset_verts (Finset.mem_filter.mp hg).1 (Finset.mem_filter.mp hg).2

lemma shapeSize : (verts D).card = D.card + 3 := by
  have hc := h.shape.size.2.2
  have hx : verts (insert f D) = f ∪ verts D := by simp [verts,Finset.biUnion_insert]
  rw [hx,Finset.union_eq_right.mpr h.used,Finset.card_insert_of_notMem h.absent] at hc
  omega

lemma tight : (verts D \ p.tips).card = D.card ∧ verts D ∩ p.tips = f := by
  have hs := Finset.subset_inter h.used h.sub
  have hq := Finset.card_le_card hs
  have := Finset.card_sdiff_add_card_inter (verts D) p.tips
  have := p.depth h.orig
  have := h.shapeSize
  have := h.size
  exact ⟨by omega,(Finset.eq_of_subset_of_card_le hs (by omega)).symm⟩
end Petal

end Fleet
end Liu757


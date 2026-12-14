module

public import OPL.Liu757.SailTrim

@[expose] public section

/-!
# Bows, counted at the actual exterior vertices
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

namespace Bows
variable (h : d.Bows u x y v z)
include h


lemma apart : ({x,y} : Finset α) ≠ {u,v,z} := by
  have := h.sizes
  intro heq;have := congrArg Finset.card heq;omega

lemma tips (hi : i ∈ ({x,y} : Finset α) ∪ {u,v,z}) : i ∈ verts d.E \ verts d.core := by
  have aux {a : Fin 7} {L : Finset α} (ha : d.Leg a L) (hh : i ∈ L) :
      i ∈ verts d.E \ verts d.core :=
    Finset.mem_sdiff.mpr ⟨subset_verts (Finset.mem_sdiff.mp ha.arm.edge).1 (Finset.mem_insert_of_mem hh),
      Finset.disjoint_left.mp ha.off hh⟩
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with (rfl|rfl)|rfl|rfl|rfl
  · exact aux h.a0 (by simp)
  · exact aux h.a1 (by simp)
  · exact aux h.a0 (by simp)
  · exact aux h.a1 (by simp)
  exact aux h.a2 (by simp)

lemma far : verts (d.sails u x y v z) ⊆ verts d.E \ verts d.core := by
  intro i hi
  obtain ⟨g,hg,hv⟩ := mem_verts.mp hi
  simp only [sails,Finset.mem_insert] at hg
  rcases hg with rfl|rfl|hh
  · exact h.tips (Finset.mem_union_left _ hv)
  · exact h.tips (Finset.mem_union_right _ hv)
  exact Finset.mem_sdiff.mpr ⟨subset_verts (mem_del.mp hh).1 hv,d.leave hh hv⟩

lemma smaller : measure (d.sails u x y v z) < measure d.E := by
  have hs := Finset.card_le_card (h.far.trans Finset.sdiff_subset)
  have hq : d.crowd.card + d.sand.card = d.E.card := inc_card_add_del ..
  rw [h.eleven] at hq
  have hc : (d.sails u x y v z).card ≤ (insert {u,v,z} d.sand).card + 1 := Finset.card_insert_le ..
  have := Finset.card_insert_le ({u,v,z} : Finset α) d.sand
  unfold measure;omega

lemma oldGood (hs : D ⊆ d.sand) (hd : Piece D) : Good d.O D := by
  apply d.src.ih _ _ _ ((d.sea).mono hs) hd
  exact measure_lt (lt_of_le_of_lt hs d.cut)

lemma newGood (hs : D ⊆ d.sails u x y v z) (hd : Piece D) :
    Good (d.chalk u x y v z) D := by
  apply d.src.ih _ _ _ (h.admiss.mono hs) hd
  exact (Nat.add_le_add (Finset.card_le_card (verts_mono hs)) (Finset.card_le_card hs)).trans_lt h.smaller

end Bows
end Dock
end Liu757

module

public import OPL.Liu757.Lantern

@[expose] public section

/-!
# Counting the six original arms and their five possible contacts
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

abbrev six : Finset (Fin 7) := {1,2,3,4,5,6}
abbrev peg (d : Dock α) (U V W T I Z : Finset α) (j : Fin 7) :=
  insert (d.ρ j) (SixLegs.row U V W T I Z j)

namespace SixLegs
variable (h : SixLegs d U V W T I Z)
include h

lemma put {j : Fin 7} (hn : j ∈ six) : d.Leg j (row U V W T I Z j) :=
  h.given (by rintro rfl; exact (show (0:Fin 7) ∉ six by decide) hn)

lemma wires : d.wires = six.image (d.peg U V W T I Z) := by
  ext e
  constructor
  · intro he
    obtain ⟨j,hj,hi⟩ := d.wire_pre he
    have hh : j ∈ six := by fin_cases j <;> first | decide | exact (hj rfl).elim
    exact Finset.mem_image.mpr ⟨j,hh,((h.put hh).arm.only (mem_inc.mp he).1 hi).symm⟩
  intro he
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
  exact mem_inc.mpr ⟨(h.put hj).arm.edge,Finset.not_disjoint_iff.mpr
    ⟨_,(h.put hj).arm.tip,d.loc j⟩⟩

lemma inject : Set.InjOn (d.peg U V W T I Z) (six : Set (Fin 7)) := by
  intro i hi j hj heq
  by_contra hn
  exact (h.put hi).dif (h.put hj) hn heq

lemma eleven : d.crowd.card = 11 := by
  have hd : Disjoint d.core d.wires := Finset.disjoint_left.mpr fun g hg hh =>
    (Finset.mem_sdiff.mp (mem_inc.mp hh).1).2 hg
  rw [d.wireshore,Finset.card_union_of_disjoint hd,d.five,h.wires,Finset.card_image_of_injOn h.inject]
  decide

lemma named (he : e ∈ d.crowd) (hi : i ∈ e) (hn : i ∉ verts d.core) :
    ∃ j ∈ six, i ∈ row U V W T I Z j ∧ d.peg U V W T I Z j = e := by
  rw [d.wireshore,h.wires] at he
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp he).resolve_left
    (fun hh => hn (subset_verts hh hi)))
  exact ⟨j,hj,(Finset.mem_insert.mp hi).resolve_left (fun hh => hn (hh.symm ▸ d.loc j)),rfl⟩

end SixLegs

abbrev Bows (d : Dock α) (u x y v z : α) :=
  d.SixLegs {u,x} {v,y} {z,x} {u,y} {v,x} {z,y}

namespace Bows
variable (h : d.Bows u x y v z)
include h

lemma contacts (he : e ∈ d.crowd) (hi : i ∈ e) (hn : i ∉ verts d.core) :
    i ∈ ({x,y} : Finset α) ∪ {u,v,z} := by
  obtain ⟨j,hj,hh,_⟩ := h.named he hi hn
  fin_cases j
  · exact ((show (0:Fin 7) ∉ six by decide) hj).elim
  · change i ∈ ({u,x} : Finset α) at hh
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at hh ⊢;tauto
  · change i ∈ ({u,y} : Finset α) at hh
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at hh ⊢;tauto
  · change i ∈ ({v,x} : Finset α) at hh
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at hh ⊢;tauto
  · change i ∈ ({v,y} : Finset α) at hh
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at hh ⊢;tauto
  · change i ∈ ({z,x} : Finset α) at hh
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at hh ⊢;tauto
  · change i ∈ ({z,y} : Finset α) at hh
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at hh ⊢;tauto

lemma sizes : ({x,y} : Finset α).card = 2 ∧ ({u,v,z} : Finset α).card = 3 ∧
    Disjoint ({x,y} : Finset α) {u,v,z} := by
  have hs := h.eleven
  have hq := d.src.gap h.tag (Finset.card_pos.mp (by omega))
  have hv : verts d.crowd ⊆ verts d.core ∪ (({x,y} : Finset α) ∪ {u,v,z}) := by
    intro i hi
    obtain ⟨e,he,hx⟩ := mem_verts.mp hi
    exact Finset.mem_union.mpr (or_iff_not_imp_left.mpr (h.contacts he hx))
  have hab := (Finset.card_le_card hv).trans (Finset.card_union_le ..)
  rw [d.seven] at hab
  have hc : ({x,y} : Finset α).card ≤ 2 := (Finset.card_insert_le ..).trans (by simp)
  have h₃ : ({u,v,z} : Finset α).card ≤ 3 :=
    (Finset.card_insert_le ..).trans (Nat.add_le_add_right
      ((Finset.card_insert_le ..).trans (by simp)) _)
  have hg := Finset.card_union_add_card_inter ({x,y} : Finset α) {u,v,z}
  exact ⟨by omega,by omega,Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))⟩

end Bows
end Dock
end Liu757

module

public import OPL.Liu757.Kite

@[expose] public section

/-!
# A six-leg interface also suitable when essentiality is not assumed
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

lemma uniform_width (hw : d.crowd ⊆ d.E ∩ d.O) (hs : F ⊆ d.wires)
    (hi : verts F ⊆ verts d.core ∪ U) :
    (F.card : ℤ) ≤ railRank d.board U + 1 := by
  obtain ⟨J,hj⟩ := rail_exists d.board U
  have hc : d.core ∪ F ⊆ d.crowd := by
    rw [d.wireshore];exact Finset.union_subset_union (Finset.Subset.refl _) hs
  have hd : Disjoint d.core F := Finset.disjoint_left.mpr fun e he hh =>
    (Finset.mem_sdiff.mp (mem_inc.mp (hs hh)).1).2 he
  have ha : J ⊆ d.sand := hj.sub.trans Finset.inter_subset_left
  have hd' : Disjoint (d.core ∪ F) J := (inc_disj d.E (verts d.core)).mono hc ha
  have hn : (d.core ∪ F ∪ J).Nonempty := by
    obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < d.core.card by rw [d.five];decide)
    exact ⟨_,Finset.mem_union_left _ (Finset.mem_union_left _ he)⟩
  have hl := d.src.gap (D:=d.core ∪ F ∪ J) (Finset.union_subset
    (hc.trans hw) (hj.sub.trans
      (Finset.inter_subset_inter (del_subset ..) (Finset.Subset.refl _)))) hn
  have hv : verts (d.core ∪ F ∪ J) ⊆ verts d.core ∪ (U ∪ verts J) := by
    rw [verts_union,verts_union]
    intro i hh
    simp only [Finset.mem_union] at hh ⊢
    rcases hh with (h|h)|h
    · exact .inl h
    · rcases Finset.mem_union.mp (hi h) with hh|hh
      · exact .inl hh
      exact .inr (.inl hh)
    exact .inr (.inr h)
  have hq := hl.trans ((Finset.card_le_card hv).trans (Finset.card_union_le ..))
  rw [Finset.card_union_of_disjoint hd',Finset.card_union_of_disjoint hd,d.five,d.seven] at hq
  rw [hj.value,rankBill]
  omega

lemma uniform_leaves (hw : d.crowd ⊆ d.E ∩ d.O) (π : Fin 7 → Finset α) (S : Finset (Fin 7))
    (hp : ∀ k ∈ S, d.Leg k (π k)) (hs : ∀ k ∈ S, π k ⊆ U) :
    (S.card : ℤ) ≤ railRank d.board U + 1 := by
  let χ (i : Fin 7) := insert (d.ρ i) (π i)
  have hi : Set.InjOn χ (S : Set (Fin 7)) := by
    intro i hi j hj he
    by_contra hn
    exact (hp i hi).dif (hp j hj) hn he
  have hn : S.image χ ⊆ d.wires := by
    intro g hg
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hg
    exact mem_inc.mpr ⟨(hp _ hi).arm.edge,
      Finset.not_disjoint_iff.mpr ⟨_,Finset.mem_insert_self ..,d.loc i⟩⟩
  have hb : verts (S.image χ) ⊆ verts d.core ∪ U := by
    intro x hx
    obtain ⟨g,hg,hx⟩ := mem_verts.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hg
    rcases Finset.mem_insert.mp hx with hh|hh
    · exact Finset.mem_union_left _ (hh.symm ▸ d.loc i)
    exact Finset.mem_union_right _ (hs i hi hh)
  have := uniform_width hw hn hb
  rwa [Finset.card_image_of_injOn hi] at this


lemma Single.bare (h : d.Single) (i : Fin 7) : d.BareAt i :=
  fun _ he hi j hj => d.inj (h.uniq he hj (d.loc j) hi (d.loc i))

lemma rekey_board (d : Dock α) (p : Compass) : (d.rekey p).board = d.board := by
  unfold board sand;rw [rekey_core];rfl

structure SixLegs (d : Dock α) (U V W T I Z : Finset α) : Prop where
  a0 : d.Leg 1 U
  a1 : d.Leg 4 V
  a2 : d.Leg 5 W
  a3 : d.Leg 2 T
  a4 : d.Leg 3 I
  a5 : d.Leg 6 Z
  tag : d.crowd ⊆ d.E ∩ d.O

namespace SixLegs
variable (h : d.SixLegs U V W T I Z)
include h

def row (U V W T I Z : Finset α) (i : Fin 7) :=
  ([∅,U,T,I,V,W,Z] : List (Finset α))[i.val]'(by exact i.isLt)

lemma given {i : Fin 7} (hi : i ≠ 0) : d.Leg i (row U V W T I Z i) := by
  fin_cases i
  · exact (hi rfl).elim
  · exact h.a0
  · exact h.a3
  · exact h.a4
  · exact h.a1
  · exact h.a2
  exact h.a5

lemma available (X : Finset α) :
    signpost U X + signpost V X + signpost W X + signpost T X + signpost I X + signpost Z X ≤ railRank d.board X + 1 := by
  let S : Finset (Fin 7) := {1,4,5,2,3,6}
  let R := row U V W T I Z
  have hs := uniform_leaves (U:=X) h.tag R (S.filter (fun i => R i ⊆ X))
    (fun i hi => h.given (by
      rintro rfl
      exact (show (0:Fin 7) ∉ S by decide) (Finset.mem_filter.mp hi).1))
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  rw [← Finset.sum_boole] at hs
  unfold S at hs
  simp only [Finset.sum_insert (by decide : (1:Fin 7) ∉ ({4,5,2,3,6}:Finset (Fin 7))),
    Finset.sum_insert (by decide : (4:Fin 7) ∉ ({5,2,3,6}:Finset (Fin 7))),
    Finset.sum_insert (by decide : (5:Fin 7) ∉ ({2,3,6}:Finset (Fin 7))),
    Finset.sum_insert (by decide : (2:Fin 7) ∉ ({3,6}:Finset (Fin 7))),
    Finset.sum_insert (by decide : (3:Fin 7) ∉ ({6}:Finset (Fin 7))),
    Finset.sum_singleton] at hs
  unfold signpost
  rw [add_assoc,add_assoc,add_assoc,add_assoc]
  exact hs

end SixLegs
end Dock
end Liu757

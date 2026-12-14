module

public import OPL.Liu757.Spyglass

@[expose] public section

/-!
# We need only four ordinary arms in the circuit rank comparison
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Dock
variable {d : Dock α}
attribute [local irreducible] f7

lemma partial_width (hw : F ⊆ d.E ∩ d.O) (hs : F ⊆ d.wires)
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
    (Finset.union_subset d.sub hw) (hj.sub.trans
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

lemma partial_leaves (π : Fin 7 → Finset α) (S : Finset (Fin 7))
    (hp : ∀ k ∈ S, d.Leg k (π k)) (hw : ∀ k ∈ S, insert (d.ρ k) (π k) ∈ d.E ∩ d.O) (hs : ∀ k ∈ S, π k ⊆ U) :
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
  have hh : S.image χ ⊆ d.E ∩ d.O := by
    intro g hg
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hg
    exact hw _ hi
  have := partial_width hh hn hb
  rwa [Finset.card_image_of_injOn hi] at this



end Dock

namespace Quay
variable (d : Quay α) [Infinite α]
attribute [local irreducible] f7

lemma fourWidth (h₁ : d.dock.Leg 1 U) (h₂ : d.dock.Leg 2 V) (h₃ : d.dock.Leg 3 W)
    (h₅ : d.dock.Leg 5 T) (hg : insert (d.dock.ρ 2) V ∈ d.E ∩ d.O) :
    3 ≤ railRank d.dock.board (U ∪ V ∪ W ∪ T) := by
  let f : Fin 7 → Finset α := fun i => if i = 1 then U else if i = 2 then V else if i = 3 then W else T
  have hh := Dock.partial_leaves (d:=d.dock) (U:=U ∪ V ∪ W ∪ T) f {1,2,3,5}
    (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl|rfl|rfl|rfl
      · exact h₁
      · exact h₂
      · exact h₃
      exact h₅)
    (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl|rfl|rfl|rfl
      · exact d.oldIn h₁ d.oneYes
      · exact hg
      · exact d.oldIn h₃ d.twoYes
      exact d.oldIn h₅ d.threeYes)
    (by
      intro k hk x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl|rfl|rfl|rfl <;> simp [f] at hx <;> simp [hx])
  rw [show ({1,2,3,5}:Finset (Fin 7)).card = 4 by decide] at hh
  omega

lemma allBlueInPlane (hc : GapCircuit (d.E ∩ d.O) d.B) :
    railRank d.dock.board d.lights ≤ 2 := by
  apply (rail_le d.greenCargo d.lights).trans
  rw [rankBill,Finset.union_eq_left.mpr d.lit,←(d.circuitCase hc).1,d.tightCargo]
  omega

end Quay
end Liu757

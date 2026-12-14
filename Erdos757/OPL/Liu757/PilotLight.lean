module

public import OPL.Liu757.FourSails

@[expose] public section

/-!
# No rank-two obstruction can use two blue arms and the opposite private one
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma rail_lonely (hq : InQ H) (hx : x ∈ U) (hn : x ∉ verts H)
    (hc : 3 ≤ U.card) : 3 ≤ railRank H U := by
  obtain ⟨A,ha⟩ := rail_exists H U
  have hl := Finset.card_erase_add_one hx
  have hv := (rail_floor hq (show 2 ≤ (U.erase x).card by omega)).trans
    (rail_le ha.sub (U.erase x))
  have ht : U ∪ verts A = insert x (U.erase x ∪ verts A) := by
    rw [←Finset.insert_union,Finset.insert_erase hx]
  have hx' : x ∉ U.erase x ∪ verts A := by
    intro hi
    rcases Finset.mem_union.mp hi with hh|hh
    · exact (Finset.mem_erase.mp hh).1 rfl
    exact hn (verts_mono ha.sub hh)
  rw [ha.value,rankBill,ht,Finset.card_insert_of_notMem hx']
  unfold rankBill at hv
  omega

namespace Quay
variable (d : Quay α) [Infinite α]
attribute [local irreducible] f7
lemma charged (h₁ : d.dock.Leg 1 U) (h₂ : d.dock.Leg 2 V) (h₃ : d.dock.Leg 3 W)
    (hg : insert (d.dock.ρ 2) V ∈ d.E ∩ d.O) :
    3 ≤ railRank d.dock.board (V ∪ W ∪ U) := by
  rcases d.ctx.second with hf|hc
  · obtain ⟨s,T,hm⟩ := d.figureCase hf
    have hn := d.blueSeparate h₃ h₁ d.twoYes d.oneYes (by decide)
    have hq : 3 ≤ railRank d.dock.board (W ∪ U) := rail_lonely d.dock.board_fair
      (Finset.mem_union_left _ (hm.through h₃ d.twoYes)) hm.lone (eq_pair h₃.two h₁.two hn)
    exact hq.trans (rail_mono _ (Finset.union_subset_union
      Finset.subset_union_right (Finset.Subset.refl _)))
  obtain ⟨T,h₅⟩ := d.blueLeg 5 d.threeYes
  have hx := d.fourWidth h₁ h₂ h₃ h₅ hg
  have hr := d.allBlueInPlane hc
  have h₁' := d.lightLeg h₁ d.oneYes
  have h₅' := d.lightLeg h₅ d.threeYes
  have hh := rail_both d.dock.board
    (show U ∪ V ∪ W ∪ T ⊆ (V ∪ W ∪ U) ∪ d.lights by
      intro x hp
      simp only [Finset.mem_union] at hp ⊢
      rcases hp with ((hi|hi)|hi)|hi
      · tauto
      · tauto
      · tauto
      exact .inr (h₅' hi))
    (show U ⊆ V ∪ W ∪ U from Finset.subset_union_right) h₁'
  rw [rail_pair d.dock.board_fair h₁.two] at hh
  omega

end Quay
end Liu757

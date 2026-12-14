module

public import OPL.Liu757.TrioRows

@[expose] public section

/-!
# A repeated exterior contact separates one of the deleted pieces
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

namespace Trio
variable (h : Trio d x y z)
include h

lemma unique_hit (he : e ∈ d.crowd) (hi : i ∈ e) (hn : i ∉ verts d.core)
    (ht : d.ρ 3 ∉ e) : i = x ∨ i = y := by
  rw [d.wireshore] at he
  have hk := (Finset.mem_union.mp he).resolve_left (fun he => hn (subset_verts he hi))
  rw [h.wires_eq] at hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl
  · simp only [gang, Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact (hn (d.loc 1)).elim
    · exact (hn (d.loc 4)).elim
    exact .inl rfl
  · simp only [gang, Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact (hn (d.loc 2)).elim
    · exact (hn (d.loc 5)).elim
    exact .inr rfl
  exact (ht (Finset.mem_insert_self ..)).elim

lemma distinct : x ≠ y := by
  intro hh
  have hz : z ≠ x := by
    intro hz
    have hm := h.many
    rw [← hh,hz] at hm
    simp at hm
  let D := del d.E {d.ρ 3}
  have hs : d.sand ⊆ D := by
    intro g hg
    exact mem_del.mpr ⟨(mem_del.mp hg).1, Finset.disjoint_singleton_right.mpr
      (fun h' => d.leave hg h' (d.loc 3))⟩
  have hn : d.sand.Nonempty := by
    have hq := (high_shore h.safe h.three (Finset.mem_insert_self ..) (d.loc 3)).2 z
      (by simp [gang]) h.zout
    by_contra hem
    have hu : fan d.E z ⊆ {d.gang 3 6 z} := by
      intro g hg
      obtain ⟨hg,hz'⟩ := mem_fan.mp hg
      have hl : g ∈ d.land := Finset.mem_sdiff.mpr ⟨hg, fun he => h.zout (subset_verts he hz')⟩
      have hw : g ∈ d.wires := by
        rw [d.wire_divide] at hl
        exact (Finset.mem_union.mp hl).resolve_right (fun he => hem ⟨g,he⟩)
      have hc : g ∈ d.crowd := by rw [d.wireshore];exact Finset.mem_union_right _ hw
      have hv : d.ρ 3 ∈ g := by
        by_contra ht
        rcases h.unique_hit hc hz' h.zout ht with h'|h'
        · exact hz h'
        exact hz (h'.trans hh.symm)
      exact Finset.mem_singleton.mpr (d.peer (show (3:Fin 7) ≠ 0 by decide)
        (mem_inc.mp hw).1 hv h.three (Finset.mem_insert_self ..))
    have hj := hq.trans ((inc_singleton d.E z).ge.trans (Finset.card_le_card hu))
    rw [Finset.card_singleton] at hj;omega
  have hg : (D \ d.sand).Nonempty := by
    obtain ⟨g,hg,hi⟩ := d.other (d.ρ 3)
    obtain ⟨u,hu⟩ := d.src.piece.clean _ (d.inside hg)
    exact ⟨g, Finset.mem_sdiff.mpr ⟨mem_del.mpr ⟨d.inside hg,Finset.disjoint_singleton_right.mpr hi⟩,
      fun ha => d.leave ha hu (subset_verts hg hu)⟩⟩
  have hp : Piece (d.sand ∪ (D \ d.sand)) := by
    rw [Finset.union_sdiff_of_subset hs];exact (Wheel.calm h.safe (d.low (by decide))).unit
  have hq := hp.two_cut Finset.disjoint_sdiff hn hg
  have ht : verts d.sand ∩ verts (D \ d.sand) ⊆ {x} := by
    intro i hi
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hi
    have hn := Finset.disjoint_left.mp (d.sea_far (Finset.Subset.refl d.sand)) hi
    obtain ⟨g,hg,hv⟩ := mem_verts.mp hj
    obtain ⟨hg,ho⟩ := Finset.mem_sdiff.mp hg
    obtain ⟨hg₁,hg₂⟩ := mem_del.mp hg
    have hc : g ∈ d.crowd := mem_inc.mpr ⟨hg₁,fun hg => ho (mem_del.mpr ⟨hg₁,hg⟩)⟩
    exact Finset.mem_singleton.mpr ((h.unique_hit hc hv hn (Finset.disjoint_singleton_right.mp hg₂)).elim
      id (fun hj => hj.trans hh.symm))
  have := hq.trans (Finset.card_le_card ht)
  rw [Finset.card_singleton] at this;omega

def turn : Compass where
  π := fun i => ([0,3,4,5,6,1,2] : List (Fin 7))[i.val]'(by exact i.isLt)
  inj := by unfold Function.Injective;decide +kernel
  keep := by unfold f7;decide +kernel

lemma rotate : Trio (d.rekey turn) z x y := by
  refine ⟨rekey_secure h.safe _,?_,?_,?_,?_,?_,?_⟩
  · rw [rekey_core];exact h.zout
  · rw [rekey_core];exact h.xout
  · rw [rekey_core];exact h.yout
  · rw [rekey_land];exact h.three
  · rw [rekey_land]
    change ({d.ρ 4,d.ρ 1,x} : Finset α) ∈ d.land
    rw [Finset.insert_comm];exact h.one
  rw [rekey_land]
  change ({d.ρ 5,d.ρ 2,y} : Finset α) ∈ d.land
  rw [Finset.insert_comm];exact h.two

lemma three_tips : ({x,y,z} : Finset α).card = 3 :=
  Finset.card_eq_three.mpr ⟨x,y,z,h.distinct,h.rotate.distinct.symm,h.rotate.rotate.distinct,rfl⟩

end Trio
end Dock
end Liu757

module

public import OPL.Liu757.Yards

@[expose] public section

/-!
# The three-wire configuration and the lower gap at its boundary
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

lemma wires_eq : d.wires = {d.gang 1 4 x,d.gang 2 5 y,d.gang 3 6 z} := by
  refine Finset.Subset.antisymm ?_ (Finset.insert_subset (d.stud h.one) (Finset.insert_subset
    (d.stud h.two) (Finset.singleton_subset_iff.mpr (d.stud h.three))))
  intro g he
  obtain ⟨i,hi,hx⟩ := d.wire_pre he
  fin_cases i
  · exact (hi rfl).elim
  · have hh : d.ρ 1 ∈ d.gang 1 4 x := by simp [gang]
    rw [d.peer (show (1:Fin 7) ≠ 0 by decide) (mem_inc.mp he).1 hx h.one hh];simp
  · have hh : d.ρ 2 ∈ d.gang 2 5 y := by simp [gang]
    rw [d.peer (show (2:Fin 7) ≠ 0 by decide) (mem_inc.mp he).1 hx h.two hh];simp
  · have hh : d.ρ 3 ∈ d.gang 3 6 z := by simp [gang]
    rw [d.peer (show (3:Fin 7) ≠ 0 by decide) (mem_inc.mp he).1 hx h.three hh];simp
  · have hh : d.ρ 4 ∈ d.gang 1 4 x := by simp [gang]
    rw [d.peer (show (4:Fin 7) ≠ 0 by decide) (mem_inc.mp he).1 hx h.one hh];simp
  · have hh : d.ρ 5 ∈ d.gang 2 5 y := by simp [gang]
    rw [d.peer (show (5:Fin 7) ≠ 0 by decide) (mem_inc.mp he).1 hx h.two hh];simp
  · have hh : d.ρ 6 ∈ d.gang 3 6 z := by simp [gang]
    rw [d.peer (show (6:Fin 7) ≠ 0 by decide) (mem_inc.mp he).1 hx h.three hh];simp

lemma damage : d.wires.card = 3 := by
  rw [h.wires_eq]
  refine Finset.card_eq_three.mpr ⟨d.gang 1 4 x,d.gang 2 5 y,d.gang 3 6 z,?_,?_,?_,rfl⟩
  · intro hh
    have hx : d.ρ 1 ∈ d.gang 2 5 y := hh ▸ (show d.ρ 1 ∈ d.gang 1 4 x from Finset.mem_insert_self ..)
    simp [gang] at hx
    exact h.yout (hx ▸ d.loc 1)
  · intro hh
    have hx : d.ρ 1 ∈ d.gang 3 6 z := hh ▸ (show d.ρ 1 ∈ d.gang 1 4 x from Finset.mem_insert_self ..)
    simp [gang] at hx
    exact h.zout (hx ▸ d.loc 1)
  intro hh
  have hx : d.ρ 2 ∈ d.gang 3 6 z := hh ▸ (show d.ρ 2 ∈ d.gang 2 5 y from Finset.mem_insert_self ..)
  simp [gang] at hx
  exact h.zout (hx ▸ d.loc 2)

lemma eight : d.crowd.card = 8 := by
  have hd : Disjoint d.core d.wires := Finset.disjoint_left.mpr fun g hg hh =>
    (Finset.mem_sdiff.mp (mem_inc.mp hh).1).2 hg
  rw [d.wireshore,Finset.card_union_of_disjoint hd,d.five,h.damage]

lemma contacts (he : e ∈ d.crowd) (hi : i ∈ e) (hn : i ∉ verts d.core) : i ∈ ({x,y,z} : Finset α) := by
  rw [d.wireshore] at he
  have hk := (Finset.mem_union.mp he).resolve_left (fun he => hn (subset_verts he hi))
  rw [h.wires_eq] at hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk ⊢
  rcases hk with rfl|rfl|rfl <;> simp only [gang,Finset.mem_insert,Finset.mem_singleton] at hi
  · rcases hi with rfl|rfl|rfl
    · exact (hn (d.loc 1)).elim
    · exact (hn (d.loc 4)).elim
    exact .inl rfl
  · rcases hi with rfl|rfl|rfl
    · exact (hn (d.loc 2)).elim
    · exact (hn (d.loc 5)).elim
    exact .inr (.inl rfl)
  rcases hi with rfl|rfl|rfl
  · exact (hn (d.loc 3)).elim
  · exact (hn (d.loc 6)).elim
  exact .inr (.inr rfl)

lemma many : 2 ≤ ({x,y,z} : Finset α).card := by
  have hg := d.src.gap (wire_tag h.safe) (Finset.card_pos.mp (by rw [h.eight];decide))
  have hs : verts d.crowd ⊆ verts d.core ∪ {x,y,z} := by
    intro i hi
    obtain ⟨e,he,hi⟩ := mem_verts.mp hi
    exact Finset.mem_union.mpr (or_iff_not_imp_left.mpr (h.contacts he hi))
  have hb := (Finset.card_le_card hs).trans (Finset.card_union_le ..)
  rw [d.seven] at hb
  rw [h.eight] at hg
  omega

end Trio
end Dock
end Liu757

module

public import OPL.Liu757.RailsWide

@[expose] public section

/-!
# The four surviving rows in the second merge with one double
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

namespace TideMark
variable (h : TideMark d D)
include h

lemma sole_x (hh : d.Lone 1 6) (ht : d.Leg 4 T)
    (he : e ∈ D) (hv : d.point ∈ e) :
    e = d.top ∨ e = insert d.point T := by
  by_cases hn : e = d.top
  · exact .inl hn
  obtain ⟨g,hg,rfl⟩ := h.source he hn
  have hgl := (Finset.mem_inter.mp hg).1
  have hne : d.ρ 1 ∉ g := fun hx => h.dark (k:=6) (.inr rfl)
    (subset_verts he (d.into (hh.first _ hgl hx) (d.nodup (by decide))))
  have ht' : d.ρ 4 ∈ g := by
    by_contra ha
    rw [close,collapse,fuse_same ha] at hv
    exact hne hv
  rw [ht.arm.only hgl ht',ht.map]
  right;rfl

lemma middle_set (hl : d.Lone 1 6) (hu : d.Leg 2 U) (hv : d.Leg 3 V) (ht : d.Leg 4 T) :
    D \ d.board ⊆ {d.top,insert d.point T,insert (d.ρ 2) U,insert (d.ρ 3) V} := by
  intro e he
  obtain ⟨he,hb⟩ := Finset.mem_sdiff.mp he
  simp only [Finset.mem_insert,Finset.mem_singleton]
  by_cases hh : e = d.top
  · exact .inl hh
  obtain ⟨g,hg,rfl,hi⟩ := h.origin he hh hb
  have hm := (Finset.mem_inter.mp hg).1
  rcases hi with hi|hi|hi|hi
  · exact (h.dark (k:=6) (.inr rfl) (subset_verts he
      (d.into (hl.first _ hm hi) (d.nodup (by decide))))).elim
  · rw [hu.arm.only hm hi,hu.map];exact .inr (.inr (.inl rfl))
  · rw [hv.arm.only hm hi,hv.map];exact .inr (.inr (.inr rfl))
  rw [ht.arm.only hm hi,ht.map];exact .inr (.inl rfl)

lemma surface (hh : d.Lone 1 6) (hu : d.Leg 2 U) (hv : d.Leg 3 V) (ht : d.Leg 4 T) :
    d.top ∈ D := by
  obtain ⟨g,hg,hn⟩ := Finset.not_subset.mp (h.avoid d.board_fair)
  have hs := h.middle_set hh hu hv ht (Finset.mem_sdiff.mpr ⟨hg,hn⟩)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · exact hg
  · obtain ⟨f,hf,hi,hn⟩ := h.touch hg (Finset.mem_insert_self ..)
    exact ((h.sole_x hh ht hf hi).resolve_right hn) ▸ hf
  · exact h.force_top (k:=2) (by decide) (by decide)
      (subset_verts hg (Finset.mem_insert_self ..))
  exact h.force_top (k:=3) (by decide) (by decide)
    (subset_verts hg (Finset.mem_insert_self ..))

lemma compressed (hh : d.Lone 1 6) (hu : d.Leg 2 U) (hv : d.Leg 3 V) (ht : d.Leg 4 T) :
    railRank d.board (U ∪ V ∪ T) ≤ 2 := by
  have heap := h.surface hh hu hv ht
  have had := h.toHazard.shrink (Finset.Subset.refl D)
  have hp : ∀ g ∈ D, d.point ∈ g → g = d.top ∨ g = insert d.point T :=
    fun _ hg hi => h.sole_x hh ht hg hi
  have h1 := had.press heap (Finset.mem_insert_self ..) hp
  have h1' := had.exact heap (Finset.mem_insert_self ..) hp
  have h2 : d.ρ 2 ∈ d.top := by simp [top]
  have h3 : d.ρ 3 ∈ d.top := by simp [top]
  obtain ⟨hU,h2'⟩ := h.lift (by decide) (by decide) hu.arm.edge hu.arm.tip heap h2
  obtain ⟨hV,h3'⟩ := h.lift (by decide) (by decide) hv.arm.edge hv.arm.tip heap h3
  rw [hu.map] at hU
  rw [hv.map] at hV
  change insert (d.ρ 2) U ∈ D at hU
  change insert (d.ρ 3) V ∈ D at hV
  have hgap : (verts D).card ≤ D.card + 1 := by
    apply h.bad.resolve_right
    intro hq
    have hlow : ∀ i ∈ d.top, deg D i = 2 := by
      intro i hi
      simp only [top,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · exact h1'
      · exact h2'
      exact h3'
    exact hq.beam heap hlow hU h2 (Finset.mem_insert_self ..) hV h3 (Finset.mem_insert_self ..)
      (hh.inner hu.arm hv.arm)
  have hs : U ∪ V ∪ T ⊆ verts D := Finset.union_subset
    (Finset.union_subset ((Finset.subset_insert ..).trans (subset_verts hU))
      ((Finset.subset_insert ..).trans (subset_verts hV)))
    ((Finset.subset_insert ..).trans (subset_verts h1))
  have hd := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hu.off,hv.off⟩,ht.off⟩
  have hn : (D \ d.board).card ≤ 3 + 1 := by
    apply le_trans (Finset.card_le_card (h.middle_set hh hu hv ht))
    iterate 3
      apply le_trans (Finset.card_insert_le _ _)
      apply Nat.add_le_add_right
    simp
  have := h.top_cap hgap heap hs hd hn;omega

end TideMark
end Dock
end Liu757

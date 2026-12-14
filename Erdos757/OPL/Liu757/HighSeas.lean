module

public import OPL.Liu757.Sextet

@[expose] public section

/-!
# Exhausting every four-arm failure at the merged spoke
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
variable (h : TideMark d D) (r' : d.Rig U V W T)
include h r'

lemma crossed : Crossed d.board U V W T := by
  by_cases hh : d.top ∈ D; swap
  · exact .inl (h.submerged r' hh)
  have h2 : d.ρ 2 ∈ d.top := by simp [top]
  have h3 : d.ρ 3 ∈ d.top := by simp [top]
  obtain ⟨hv,h2'⟩ := h.lift (by decide) (by decide) r'.two.arm.edge r'.two.arm.tip hh h2
  obtain ⟨hw,h3'⟩ := h.lift (by decide) (by decide) r'.three.arm.edge r'.three.arm.tip hh h3
  rw [r'.two.map] at hv
  rw [r'.three.map] at hw
  change insert (d.ρ 2) V ∈ D at hv
  change insert (d.ρ 3) W ∈ D at hw
  have hj : V ∪ W ⊆ verts D := Finset.union_subset
    ((Finset.subset_insert ..).trans (subset_verts hv))
    ((Finset.subset_insert ..).trans (subset_verts hw))
  have ho := Finset.disjoint_union_left.mpr ⟨r'.two.off,r'.three.off⟩
  have hd : Disjoint (insert (d.ρ 2) V) (insert (d.ρ 3) W) := by
    rw [Finset.disjoint_insert_left,Finset.disjoint_insert_right]
    exact ⟨fun hh => (Finset.mem_insert.mp hh).elim (d.nodup (by decide))
      (r'.three.avoids _),r'.two.avoids _,r'.inner⟩
  have hbot := h.toHazard.shrink (Finset.Subset.refl D)
  have fewer : ∀ {S : Finset α}, Disjoint S (verts d.core) →
      (∀ e ∈ D, d.point ∈ e → e = d.top ∨ e = insert d.point S) →
      D \ d.board ⊆ {d.top,insert (d.ρ 2) V,insert (d.ρ 3) W, insert d.point S} →
      railRank d.board (V ∪ W ∪ S) ≤ 2 := by
    intro S hs he hq
    have h1 := hbot.press hh (show d.point ∈ d.top from Finset.mem_insert_self ..) he
    have h1' := hbot.exact hh (show d.point ∈ d.top from Finset.mem_insert_self ..) he
    have hg : (verts D).card ≤ D.card + 1 := by
      apply h.bad.resolve_right
      intro hp
      apply hp.beam hh _ hv h2 (Finset.mem_insert_self ..) hw h3 (Finset.mem_insert_self ..) hd
      intro i hi
      simp only [top,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · exact h1'
      · exact h2'
      exact h3'
    have hm : (D \ d.board).card ≤ 3 + 1 := by
      apply le_trans (Finset.card_le_card hq)
      iterate 3
        apply le_trans (Finset.card_insert_le _ _)
        apply Nat.add_le_add_right
      simp
    have hh' := h.top_cap hg hh
      (Finset.union_subset hj ((Finset.subset_insert ..).trans (subset_verts h1)))
      (Finset.disjoint_union_left.mpr ⟨ho,hs⟩) hm
    omega
  right
  by_cases hu : insert d.point U ∈ D
  swap
  · right;right;left
    apply fewer r'.four.off
    · intro e he hx
      rcases h.hook r' he hx with hh|rfl|hh
      · exact .inl hh
      · contradiction
      exact .inr hh
    intro e he
    have hm := h.rack r' he
    have hn : e ≠ insert d.point U := fun eq => hu (eq ▸ (Finset.mem_sdiff.mp he).1)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm ⊢
    tauto
  by_cases ht : insert d.point T ∈ D
  swap
  · right;left
    apply fewer r'.one.off
    · intro e he hx
      rcases h.hook r' he hx with hh|hh|rfl
      · exact .inl hh
      · exact .inr hh
      contradiction
    intro e he
    have hm := h.rack r' he
    have hn : e ≠ insert d.point T := fun eq => ht (eq ▸ (Finset.mem_sdiff.mp he).1)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm ⊢
    tauto
  have hu' := (Finset.subset_insert ..).trans (subset_verts hu)
  have ht' := (Finset.subset_insert ..).trans (subset_verts ht)
  rcases h.bad with hg|hg
  · left
    have hm : (D \ d.board).card ≤ 4 + 1 := by
      apply le_trans (Finset.card_le_card (h.rack r'))
      iterate 4
        apply le_trans (Finset.card_insert_le _ _)
        apply Nat.add_le_add_right
      simp
    rw [Finset.union_assoc U V W]
    have := h.top_cap hg hh (Finset.union_subset (Finset.union_subset hu' hj) ht')
      (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨r'.one.off,ho⟩,r'.four.off⟩) hm
    omega
  right;right;right
  have hc := hg.spoke hh hv h2 (Finset.mem_insert_self ..) h2' hw h3
    (Finset.mem_insert_self ..) h3' hd
  have hclk : d.top ⊆ verts d.core := (subset_verts
    (show d.top ∈ d.fixed from Finset.mem_insert_self ..)).trans d.internal
  have hlim : (verts D \ d.top).card = 4 := by
    rw [Finset.card_sdiff_of_subset (subset_verts hh),hc,d.head3]
  have even : ∀ {S : Finset α}, S ⊆ verts D → Disjoint S (verts d.core) →
      S.card = 4 → S = verts D \ d.top := by
    intro S hs ho hc
    apply Finset.eq_of_subset_of_card_le _ (hlim.trans hc.symm).le
    exact fun _ hi => Finset.mem_sdiff.mpr ⟨hs hi,fun hg => Finset.disjoint_left.mp ho hi (hclk hg)⟩
  apply Eq.trans (even (Finset.union_subset hu' ht')
    (Finset.disjoint_union_left.mpr ⟨r'.one.off,r'.four.off⟩) (by
      rw [Finset.card_union_of_disjoint r'.outer,r'.one.two,r'.four.two]))
  exact (even hj ho (by rw [Finset.card_union_of_disjoint r'.inner,r'.two.two,r'.three.two])).symm

end TideMark
end Dock
end Liu757

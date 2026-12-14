module

public import OPL.Liu757.PilotLight

@[expose] public section

/-!
# A nonordinary fourth arm could only produce a rank-two three-arm certificate
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Dock.TideMark
attribute [local irreducible] f7
variable {d : Dock α} (h : TideMark d D) (hu : d.Leg 1 U)
  (hf : Pendant d.land f d.t) (hn : f ∉ d.O)
include h hu hf hn

lemma isolate (he : e ∈ D) (hv : d.point ∈ e) :
    e = d.top ∨ e = insert d.point U := by
  by_cases ht : e = d.top
  · exact .inl ht
  obtain ⟨g,hg,rfl⟩ := h.source he ht
  obtain ⟨hL,hO⟩ := Finset.mem_inter.mp hg
  by_cases hh : d.t ∈ g
  · exact (hn (hf.only hL hh ▸ hO)).elim
  rw [close,collapse,fuse_same hh] at hv ⊢
  exact .inr (hu.arm.only hL hv)

lemma showTip : d.top ∈ D := by
  by_contra ht
  obtain ⟨e,he,hb⟩ := Finset.not_subset.mp (h.avoid d.board_fair)
  obtain ⟨g,hg,rfl,hi⟩ := h.origin he (fun hh => ht (hh ▸ he)) hb
  rcases hi with hi|hi|hi|hi
  · have hh := d.into hi d.diff
    obtain ⟨z,hz,hx,hne⟩ := h.touch he hh
    exact hne (((h.isolate hu hf hn hz hx).resolve_left (fun hh => ht (hh ▸ hz))).trans
      ((h.isolate hu hf hn he hh).resolve_left (fun hh => ht (hh ▸ he))).symm)
  · exact ht (h.force_top (k:=2) (by decide) (by decide)
      (subset_verts he (d.into hi (d.nodup (by decide)))))
  · exact ht (h.force_top (k:=3) (by decide) (by decide)
      (subset_verts he (d.into hi (d.nodup (by decide)))))
  exact hn (hf.only (Finset.mem_inter.mp hg).1 hi ▸ (Finset.mem_inter.mp hg).2)

lemma smallRank (hv' : d.Leg 2 V) (hw' : d.Leg 3 W) (hvw : Disjoint V W) :
    railRank d.board (V ∪ W ∪ U) ≤ 2 := by
  have hh := h.showTip hu hf hn
  have h2 : d.ρ 2 ∈ d.top := by simp [top]
  have h3 : d.ρ 3 ∈ d.top := by simp [top]
  obtain ⟨hv,h2'⟩ := h.lift (by decide) (by decide) hv'.arm.edge hv'.arm.tip hh h2
  obtain ⟨hw,h3'⟩ := h.lift (by decide) (by decide) hw'.arm.edge hw'.arm.tip hh h3
  rw [hv'.map] at hv
  rw [hw'.map] at hw
  change insert (d.ρ 2) V ∈ D at hv
  change insert (d.ρ 3) W ∈ D at hw
  have hj : V ∪ W ⊆ verts D := Finset.union_subset
    ((Finset.subset_insert ..).trans (subset_verts hv))
    ((Finset.subset_insert ..).trans (subset_verts hw))
  have ho := Finset.disjoint_union_left.mpr ⟨hv'.off,hw'.off⟩
  have hd : Disjoint (insert (d.ρ 2) V) (insert (d.ρ 3) W) := by
    rw [Finset.disjoint_insert_left,Finset.disjoint_insert_right]
    exact ⟨fun hh => (Finset.mem_insert.mp hh).elim (d.nodup (by decide))
      (hw'.avoids _),hv'.avoids _,hvw⟩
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
  apply fewer hu.off (fun _ he hx => h.isolate hu hf hn he hx)
  intro e he
  obtain ⟨he,hb⟩ := Finset.mem_sdiff.mp he
  simp only [Finset.mem_insert,Finset.mem_singleton]
  by_cases hh : e = d.top
  · exact .inl hh
  obtain ⟨g,hg,rfl,hi⟩ := h.origin he hh hb
  have hm := (Finset.mem_inter.mp hg).1
  rcases hi with hi|hi|hi|hi
  · rw [hu.arm.only hm hi,hu.map];exact .inr (.inr (.inr rfl))
  · rw [hv'.arm.only hm hi,hv'.map];exact .inr (.inl rfl)
  · rw [hw'.arm.only hm hi,hw'.map];exact .inr (.inr (.inl rfl))
  exact (hn (hf.only hm hi ▸ (Finset.mem_inter.mp hg).2)).elim
end Dock.TideMark
end Liu757

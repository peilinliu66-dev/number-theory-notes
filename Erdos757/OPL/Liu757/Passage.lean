module

public import OPL.Liu757.Confluence

@[expose] public section

/-!
# Joining the two shores by the two remaining ordinary triples
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

variable {w : α}

namespace SplitFlow
variable (h : SplitFlow d e f w W)
include h

lemma west : verts (d.front e f W) ⊆ W := by
  intro i hi
  obtain ⟨g,hg,hx⟩ := mem_verts.mp hi
  exact (Finset.mem_filter.mp hg).2 hx

lemma east (hv : v ∈ verts (d.back e f W)) (hw : v ∈ W) : v = d.point := by
  obtain ⟨g,hg,hx⟩ := mem_verts.mp hv
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hg
  by_contra hn
  exact Finset.disjoint_left.mp (Finset.mem_filter.mp hi).2 (d.fetch hx hn) hw

lemma narrow : (verts (d.front e f W) ∩ verts (d.back e f W)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact (h.east (Finset.mem_inter.mp hx).2 (h.west (Finset.mem_inter.mp hx).1)).trans
    (h.east (Finset.mem_inter.mp hy).2 (h.west (Finset.mem_inter.mp hy).1)).symm

lemma bank : InQ (d.front e f W) ∧ InQ (d.back e f W) := by
  have hs : InQ (d.keep e f ∩ d.O) := d.old_labels.mono
    (Finset.inter_subset_inter Finset.sdiff_subset (Finset.Subset.refl _))
  refine ⟨hs.mono (Finset.filter_subset ..),?_⟩
  let B := (d.keep e f ∩ d.O).filter (fun g => Disjoint g W)
  have hr : d.back e f W = printRows (Equiv.swap d.t d.point) B := by
    apply Finset.image_congr
    intro g hg
    apply Finset.image_congr
    intro i hi
    have hn : i ≠ d.point := fun he =>
      Finset.disjoint_left.mp (Finset.mem_filter.mp hg).2 hi (he.symm ▸ h.a)
    by_cases ht : i = d.t
    · subst i;rw [collapse,t,fuse_apply];exact (Equiv.swap_apply_left ..).symm
    rw [collapse,fuse_other ht];exact (Equiv.swap_apply_of_ne_of_ne ht hn).symm
  have hc := h.hall
  rw [h.lake,hr] at hc
  rw [hr]
  exact (hs.mono (show B ⊆ d.keep e f ∩ d.O from Finset.filter_subset ..)).relabel
    _ (hc.mono Finset.subset_union_right)

lemma miss : d.ρ 2 ∉ verts (d.wharf e f) ∧ d.ρ 5 ∉ verts (d.wharf e f) ∧
    d.hub ∉ verts (d.wharf e f) := by
  have hh : ∀ {v : α}, v ∈ verts (d.wharf e f) → v ≠ d.point → ∃ g ∈ d.keep e f, v ∈ g := by
    intro v hv hn
    obtain ⟨g,hg,hv⟩ := mem_verts.mp hv
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hg
    exact ⟨k,(Finset.mem_inter.mp hk).1,d.fetch hv hn⟩
  refine ⟨fun hv => ?_,fun hv => ?_,fun hv => ?_⟩
  · obtain ⟨g,hg,hi⟩ := hh hv (d.nodup (by decide))
    obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp hg
    exact hn (Finset.mem_insert.mpr (.inl (h.first.only hg hi)))
  · obtain ⟨g,hg,hi⟩ := hh hv (d.nodup (by decide))
    obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp hg
    exact hn (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (h.second.only hg hi))))
  obtain ⟨g,hg,hi⟩ := hh hv (d.nodup (by decide))
  exact d.no_hub (Finset.mem_sdiff.mp hg).1 hi

lemma across : InQ (insert d.top (insert e (d.wharf e f))) := by
  have hl := h.linear
  rw [h.whole] at hl
  have hm := hl.mono (show insert d.top (insert e (d.wharf e f)) ⊆ _ by
    intro i hi;simp [hi])
  have he : d.top ≠ e := by
    intro hh
    exact h.outside (d.internal (subset_verts (Finset.mem_insert_self ..) (hh.symm ▸ h.hit)))
  have hn := h.miss.1
  rw [h.lake] at hn hm ⊢
  exact InQ.two_shores h.bank.1 h.bank.2 h.narrow hm (show d.ρ 2 ∈ d.top by simp [top])
    h.first.tip he hn (show d.ρ 3 ∈ d.top by simp [top]) (d.nodup (by decide))
    (fun hh => h.c (h.west hh)) h.hit (fun he => h.outside (he.symm ▸ d.loc 2))
    (fun hv => h.outside ((h.east hv h.cross).symm ▸ d.loc 1))
end SplitFlow
end Dock
end Liu757

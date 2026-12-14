module

public import OPL.Liu757.LoneWire

@[expose] public section

/-!
# The two kinds of disjoint merge in the one-double case
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

lemma mount (hw : d.secure) (hl : d.Unlinked) (ha : Arms d e f)
    (hne : ¬ Disjoint e f) : ∃ w, Over d e f w := by
  obtain ⟨w,he,hf⟩ := Finset.not_disjoint_iff.mp hne
  exact ⟨w,ha,Wheel.calm hw (d.low (by decide)),he,hf,hl⟩

lemma Lone.parallel (h : d.Lone 2 5) (he : Pendant d.land e d.point)
    (hf : Pendant d.land f d.t) : Disjoint e f := by
  have h1 := h.singles 1 (by decide) (by decide)
  have h4 := h.singles 4 (by decide) (by decide)
  have h3 := h.singles 3 (by decide) (by decide)
  have hu : d.Unlinked := fun _ hg hx hy => h3.avoid (by decide) (Finset.mem_inter.mp hg).1 hy hx
  have ha : Arms d e f := ⟨he,hf,fun hh => h1.avoid
    (show (4:Fin 7) ≠ 1 by decide) he.edge he.tip (hh.symm ▸ hf.tip)⟩
  by_contra hn
  obtain ⟨w,hw⟩ := mount h.safe hu ha hn
  obtain ⟨W,hW⟩ := hw.border
  obtain ⟨g,hg⟩ := d.root (show (2:Fin 7) ≠ 0 by decide)
  have hk : g ∈ d.keep e f := by
    refine Finset.mem_sdiff.mpr ⟨hg.edge,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl)
    · exact h1.avoid (by decide) he.edge he.tip hg.tip
    exact h4.avoid (by decide) hf.edge hf.tip hg.tip
  have hs := (hW.sort _ hk).resolve_right (fun hh =>
    Finset.disjoint_left.mp hh hg.tip (hW.top (by simp [top])))
  exact Finset.disjoint_left.mp hW.foot (by simp [foot]) (hs (h.first g hg.edge hg.tip))

lemma Lone.inner (h : d.Lone 1 6) (he : Pendant d.land e (d.ρ 2))
    (hf : Pendant d.land f (d.ρ 3)) : Disjoint e f := by
  have hr : (d.rekey (pilot 6)).Lone 2 5 := h.pilot_at 6 rfl rfl
  apply hr.parallel
  · rw [rekey_land];exact he
  rw [rekey_land];exact hf

lemma Lone.outer_arms (h : d.Lone 1 6) (he : Pendant d.land e d.point)
    (hf : Pendant d.land f d.t) : Arms d e f :=
  ⟨he,hf,fun hh => (h.singles 4 (by decide) (by decide)).avoid (show (1:Fin 7) ≠ 4 by decide)
    hf.edge hf.tip (hh ▸ he.tip)⟩

lemma Over.unhit {w : α} (h : Over d e f w) (hm : d.ρ 6 ∈ e)
    (hg : g ∈ d.shortdeck e f w) (hn : g ≠ d.foot) : d.ρ 6 ∉ g := by
  rcases Finset.mem_union.mp hg with hg|hg
  · have he := (Finset.mem_insert.mp hg).resolve_right (fun hh => hn (Finset.mem_singleton.mp hh))
    subst g;simp [top]
  rcases Finset.mem_insert.mp hg with hh|hg
  · subst g;simp [tie,point,Ne.symm (h.not_rim 6)]
  intro hi
  have he := d.peer (show (6:Fin 7) ≠ 0 by decide) (h.wk hg) hi h.first.edge hm
  exact (h.miss hg).1 (he.symm ▸ h.first.tip)

lemma Over.double_out {w : α} (h : Over d e f w) (hm : d.ρ 6 ∈ e)
    (hk : g ∈ d.keep e f) (hi : d.ρ 5 ∈ g) : False := by
  obtain ⟨P,hp⟩ := h.admiss.clean.reduce
  obtain ⟨_,_,hl,hr⟩ := h.sound.tight_count hp rfl
  change d.foot ∈ total P at hl
  obtain ⟨D,hd,ht⟩ := mem_total.mp hl
  have he : (d.mooring e f w).old = d.cabin e f w := h.transit.left
  rw [he] at hr
  have hg := hp.toPacking.used hd (hr (Finset.mem_insert_of_mem hk))
    (subset_verts ht (show d.ρ 5 ∈ d.foot by simp [foot])) hi
  have hn : g ≠ d.foot := fun hh => d.no_hub (h.wk hk) (hh.symm ▸ (show d.hub ∈ d.foot from Finset.mem_insert_self ..))
  have hq := (hp.piece D hd).ports ht (Finset.one_lt_card.mpr ⟨g,hg,_,ht,hn⟩)
  have hs : d.foot ∩ verts (D.erase d.foot) ⊆ {d.ρ 5} := by
    intro i hx
    obtain ⟨hx,hm'⟩ := Finset.mem_inter.mp hx
    obtain ⟨k,hh,hk'⟩ := mem_verts.mp hm'
    obtain ⟨hb,hh⟩ := Finset.mem_erase.mp hh
    have hv := hp.sub (sub_total hd hh)
    simp only [foot,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact (hb (h.transit.pendant.only hv hk')).elim
    · exact Finset.mem_singleton_self ..
    exact (h.unhit hm hv hb hk').elim
  have := hq.trans (Finset.card_le_card hs)
  rw [Finset.card_singleton] at this;omega

lemma Lone.outer (h : d.Lone 1 6) (he : Pendant d.land e d.point)
    (hf : Pendant d.land f d.t) : Disjoint e f := by
  have hu : d.Unlinked := fun _ hg hx => (h.singles 2 (by decide) (by decide)).avoid
    (by decide) (Finset.mem_inter.mp hg).1 hx
  by_contra hn
  obtain ⟨w,hw⟩ := mount h.safe hu (h.outer_arms he hf) hn
  obtain ⟨g,hg⟩ := d.root (show (5:Fin 7) ≠ 0 by decide)
  apply hw.double_out (h.first _ he.edge he.tip) _ hg.tip
  refine Finset.mem_sdiff.mpr ⟨hg.edge,?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton]
  have h5 := h.singles 5 (by decide) (by decide)
  rintro (rfl|rfl)
  · exact h5.avoid (show (1:Fin 7) ≠ 5 by decide) hg.edge hg.tip he.tip
  exact h5.avoid (show (4:Fin 7) ≠ 5 by decide) hg.edge hg.tip hf.tip

end Dock
end Liu757

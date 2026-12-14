module

public import OPL.Liu757.SeaGlass

@[expose] public section

/-!
# A failed merge cannot use a peeled row
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

structure TideMark (d : Dock α) (D : Family α) : Prop extends Hazard d.seam D where
  smooth : d.Smooth

lemma tide (hw : d.secure) (ha : Arms d e f) (hd : Disjoint e f)
    (hy : d.BareAt 2) (hz : d.BareAt 3) : ∃ D, d.TideMark D := by
  obtain ⟨D,h⟩ := failed_merge hw ha hd hy hz
  exact ⟨D,h,ha.smooth hw hd⟩

namespace TideMark
variable (h : TideMark d D)
include h

lemma deck : D ⊆ d.deck := by
  intro I hi
  rcases Finset.mem_union.mp (h.sub hi) with hi|hi
  · exact Finset.mem_union_left _ hi
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hg).1)

lemma peel : d.foot ∉ D := (h.toHazard.shrink h.deck).nonleaf h.smooth.transit.pendant

lemma source (he : e ∈ D) (hn : e ≠ d.top) : ∃ g ∈ d.land ∩ d.O, d.close g = e := by
  have hs : e ∉ d.fixed := by
    simp only [fixed,Finset.mem_insert,Finset.mem_singleton]
    exact not_or.mpr ⟨hn,fun hh => h.peel (hh ▸ he)⟩
  exact Finset.mem_image.mp ((Finset.mem_union.mp (h.sub he)).resolve_left hs)

lemma own {k : Fin 7} (hk : k ≠ 0) (hm : k ≠ 1) (hg : g ∈ d.land) (hx : d.ρ k ∈ g)
    (he : e ∈ D) (hv : d.ρ k ∈ e) : e = d.top ∨ e = d.close g := by
  by_cases hn : e = d.top
  · exact .inl hn
  obtain ⟨f,hf,rfl⟩ := h.source he hn
  exact .inr (congrArg d.close
    (d.peer hk (Finset.mem_inter.mp hf).1 (d.fetch hv (d.nodup hm)) hg hx))

lemma force_top {k : Fin 7} (hk : k ≠ 0) (hm : k ≠ 1) (hc : d.ρ k ∈ verts D) :
    d.top ∈ D := by
  obtain ⟨g,hg⟩ := d.root hk
  have hh : ∀ e ∈ D, d.ρ k ∈ e → e = d.top ∨ e = d.close g := fun _ =>
    h.own hk hm hg.edge hg.tip
  obtain ⟨e,he,hi⟩ := mem_verts.mp hc
  obtain ⟨f,hf,hj,hn⟩ := h.touch he hi
  by_contra ht
  have h₁ := (hh e he hi).resolve_left (fun hh => ht (hh ▸ he))
  have h₂ := (hh f hf hj).resolve_left (fun hh => ht (hh ▸ hf))
  exact hn (h₂.trans h₁.symm)

lemma dark {k : Fin 7} (hk : k = 5 ∨ k = 6) : d.ρ k ∉ verts D := by
  intro hv
  obtain ⟨e,he,hi⟩ := mem_verts.mp hv
  have hk0 : k ≠ 0 := by rcases hk with rfl|rfl <;> decide
  have hk1 : k ≠ 1 := by rcases hk with rfl|rfl <;> decide
  have ht : d.ρ k ∉ d.top := by rcases hk with rfl|rfl <;> simp [top]
  obtain ⟨g,hg⟩ := d.root hk0
  have ho : ∀ e ∈ D, d.ρ k ∈ e → e = d.close g := fun _ he hi =>
    (h.own hk0 hk1 hg.edge hg.tip he hi).resolve_left (fun hh => ht (hh ▸ hi))
  obtain ⟨f,hf,hj,hn⟩ := h.touch he hi
  exact hn ((ho f hf hj).trans (ho e he hi).symm)

lemma lift {k : Fin 7} (hk : k ≠ 0) (hm : k ≠ 1) (hg : g ∈ d.land) (hx : d.ρ k ∈ g)
    (ht : d.top ∈ D) (hi : d.ρ k ∈ d.top) : d.close g ∈ D ∧ deg D (d.ρ k) = 2 := by
  have had : Hazard D D := h.toHazard.shrink (Finset.Subset.refl D)
  have hf : ∀ e ∈ D, d.ρ k ∈ e → e = d.top ∨ e = d.close g :=
    fun _ he hi => h.own hk hm hg hx he hi
  exact ⟨had.press ht hi hf,had.exact ht hi hf⟩

lemma origin (he : e ∈ D) (hn : e ≠ d.top) (hb : e ∉ d.board) :
    ∃ g ∈ d.land ∩ d.O, d.close g = e ∧
      (d.ρ 1 ∈ g ∨ d.ρ 2 ∈ g ∨ d.ρ 3 ∈ g ∨ d.ρ 4 ∈ g) := by
  obtain ⟨g,hg,rfl⟩ := h.source he hn
  have hc : g ∈ d.wires := by
    have hh := (Finset.mem_inter.mp hg).1
    rw [d.wire_divide] at hh
    apply (Finset.mem_union.mp hh).resolve_right
    intro hs;rw [d.sand_eq hs] at hb
    exact hb (Finset.mem_inter.mpr ⟨hs,(Finset.mem_inter.mp hg).2⟩)
  obtain ⟨k,hk,hi⟩ := d.wire_pre hc
  refine ⟨g,hg,rfl,?_⟩
  have hx := subset_verts he (Finset.mem_image_of_mem d.collapse hi)
  rw [d.collapse_on] at hx
  fin_cases k
  · exact (hk rfl).elim
  · exact .inl hi
  · exact .inr (.inl hi)
  · exact .inr (.inr (.inl hi))
  · exact .inr (.inr (.inr hi))
  · exact (h.dark (k:=5) (.inl rfl) hx).elim
  exact (h.dark (k:=6) (.inr rfl) hx).elim

end TideMark
end Dock
end Liu757

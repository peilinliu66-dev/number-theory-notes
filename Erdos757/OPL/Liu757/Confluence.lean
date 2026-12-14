module

public import OPL.Liu757.Floodgate

@[expose] public section

/-!
# A second merge across a certified two-shore separation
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

structure SplitFlow (d : Dock α) (e f : Finset α) (w : α) (W : Finset α) : Prop where
  hw : d.secure
  single : d.Single
  first : Pendant d.land e (d.ρ 2)
  second : Pendant d.land f (d.ρ 5)
  hit : w ∈ e
  outside : w ∉ verts d.core
  cross : w ∈ W
  a : d.point ∈ W
  b : d.t ∉ W
  c : d.ρ 3 ∉ W
  sort : ∀ g ∈ d.keep e f, g ⊆ W ∨ Disjoint g W

abbrev front (d : Dock α) (e f : Finset α) (W : Finset α) :=
  (d.keep e f ∩ d.O).filter (· ⊆ W)
abbrev back (d : Dock α) (e f : Finset α) (W : Finset α) :=
  ((d.keep e f ∩ d.O).filter (fun g => Disjoint g W)).image d.close
abbrev wharf (d : Dock α) (e f : Finset α) := (d.keep e f ∩ d.O).image d.close

namespace SplitFlow
variable (h : SplitFlow d e f w W)
include h

lemma yard {m : Fin 7} (hm : m ≠ 2) (hm' : m ≠ 5)
    (hg : g ∈ d.land) (hh : d.ρ m ∈ g) : g ∈ d.keep e f := by
  apply Finset.mem_sdiff.mpr
  refine ⟨hg,?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro (rfl|rfl)
  · exact h.single.other hm hg hh h.first.tip
  exact h.single.other hm' hg hh h.second.tip

lemma dual : ∃ I J, Arms d I J ∧ Disjoint I J := by
  obtain ⟨I,hI⟩ := d.root (show (1:Fin 7) ≠ 0 by decide)
  obtain ⟨J,hJ⟩ := d.root (show (4:Fin 7) ≠ 0 by decide)
  have hr := h.sort I (h.yard (by decide) (by decide) hI.edge hI.tip)
  have hs := h.sort J (h.yard (by decide) (by decide) hJ.edge hJ.tip)
  have hi := hr.resolve_right (fun hh => Finset.disjoint_left.mp hh hI.tip h.a)
  have hj := hs.resolve_left (fun hh => h.b (hh hJ.tip))
  exact ⟨I,J,h.single.arms hI hJ,Disjoint.mono_left hi hj.symm⟩

lemma linear : IsL3 d.seam := by
  obtain ⟨_,_,ha,hd⟩ := h.dual
  exact h.single.linear h.hw ha hd

lemma lake : d.wharf e f = d.front e f W ∪ d.back e f W := by
  refine Finset.Subset.antisymm ?_ ?_
  · intro g hg
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hg
    rcases h.sort _ (Finset.mem_inter.mp hk).1 with h'|h'
    · rw [close,collapse,fuse_same (show d.t ∉ k from fun hi => h.b (h' hi))]
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk,h'⟩)
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hk,h'⟩))
  intro g hg
  rcases Finset.mem_union.mp hg with hh|hh
  · obtain ⟨hk,h'⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_image.mpr ⟨_,hk,fuse_same (show d.t ∉ g from fun hi => h.b (h' hi))⟩
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hh
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hk).1

lemma row : d.close e = e := fuse_same (h.single.other (by decide) h.first.edge h.first.tip)
lemma line : d.close f = f := fuse_same (h.single.other (by decide) h.second.edge h.second.tip)

lemma whole : d.seam = insert d.foot (insert f (insert d.top (insert e (d.wharf e f)))) := by
  have he := (high_shore h.hw h.first.edge h.first.tip (d.loc 2)).1
  have hf := (high_shore h.hw h.second.edge h.second.tip (d.loc 5)).1
  have hq : d.land ∩ d.O = insert e (insert f (d.keep e f ∩ d.O)) := by
    have hk := h.first.edge
    have hl := h.second.edge
    ext i;simp only [keep,Finset.mem_insert,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_singleton]
    grind
  rw [seam,hq,Finset.image_insert,Finset.image_insert,h.row,h.line]
  ext;simp only [fixed,wharf,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto

lemma hall : IsL3 (d.wharf e f) := by
  have hl := h.linear
  rw [h.whole] at hl
  apply hl.mono
  intro i hi;simp [hi]

end SplitFlow
end Dock
end Liu757

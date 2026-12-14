module

public import OPL.Liu757.Mortise

@[expose] public section

/-!
# The true comparison system is the rim deletion, not the original wheel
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
namespace Over
variable (h : Over d e f w)
include h

lemma doomed : f ∉ d.keep e f := fun hh => (h.miss hh).2 h.second.tip

lemma external (hn : i ∉ verts d.core) :
    deg d.wick i ≤ deg (d.shortdeck e f w) i + deg (d.wake f w) i := by
  have he : d.wick.filter (i ∈ ·) ⊆ (d.wick \ d.core).filter (i ∈ ·) := by
    intro g hg
    obtain ⟨hg,hx⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hg,fun hi => hn (subset_verts hi hx)⟩,hx⟩
  have h0 : deg d.wick i ≤ deg (d.wick \ d.core) i := Finset.card_le_card he
  rw [h.old_rows,←Finset.singleton_union,deg_union (by simp [h.doomed]),deg_single] at h0
  have hm := deg_subset (show d.cabin e f w ⊆ d.shortdeck e f w from Finset.subset_union_right) i
  rw [cabin,←Finset.singleton_union,deg_union (by simp [h.distinct]),deg_single] at hm
  have ht : i ≠ d.t := fun he => hn (by subst i;exact d.loc 4)
  rw [wake,deg_single]
  by_cases hw : i = w
  · have h' : i ∈ d.tie w := by simp [tie,hw]
    simp only [h',↓reduceIte] at hm
    split_ifs at * <;> omega
  simp only [Finset.mem_erase,hw,ht,ne_eq,not_false_eq_true,true_and]
  split_ifs at * <;> omega

lemma voyage : Voyage d.O d.wick (d.tag e f) (d.shortdeck e f w) d.core
    (d.wake f w) d.fixed id {f} := by
  refine ⟨h.calm.arm_sharp,?_,?_,?_,fun _ _ _ _ hh _ => hh,
    fun _ _ _ _ => rfl,fun _ _ _ _ _ _ hh => hh,fun _ => h.external⟩
  · obtain ⟨g,hg,hn⟩ := d.other d.point
    refine (Finset.ssubset_iff_of_subset (del_subset ..)).mpr
      ⟨g,mem_del.mpr ⟨d.inside hg,Finset.disjoint_singleton_right.mpr hn⟩,?_⟩
    intro he
    obtain ⟨i,hi⟩ := d.src.piece.clean _ (d.inside hg)
    exact Finset.disjoint_left.mp (mem_del.mp he).2 hi (subset_verts hg hi)
  · rw [h.base];exact fun g hg => h.label (h.sand_keep hg)
  intro g hg hn
  rw [h.old_rows] at hg
  rw [shortdeck,h.transit.left]
  exact Finset.mem_insert_of_mem ((Finset.mem_insert.mp hg).resolve_left
    (fun hh => hn (Finset.mem_singleton.mpr hh)))

lemma present : d.tie w ∈ d.shortdeck e f w :=
  Finset.mem_union_right _ (Finset.mem_insert_self ..)

lemma one_of (hg : g ∈ d.shortdeck e f w) (hx : d.point ∈ g) :
    g = d.top ∨ g = d.tie w := by
  rcases Finset.mem_union.mp hg with hh|hh
  · rcases Finset.mem_insert.mp hh with hh|hh
    · exact .inl hh
    rw [Finset.mem_singleton.mp hh] at hx
    exact (Finset.disjoint_left.mp d.cross (Finset.mem_insert_self ..) hx).elim
  exact .inr ((Finset.mem_insert.mp hh).resolve_right (fun hk => (h.miss hk).1 hx))

lemma refit : Refit d d.wick (d.tag e f) (d.shortdeck e f w) (d.wake f w) id {f} 1 := by
  refine h.transit.refit h.admiss h.voyage (del_subset ..) (by decide) (by simp) h.ghost ?_ ?_ ?_
  · intro g hg ho
    have hh := (Finset.mem_insert.mp hg).resolve_left (fun hh => h.pair_red (hh ▸ ho))
    exact .inl (Finset.mem_inter.mpr ⟨h.keep_sub hh,(h.label hh).mp ho⟩)
  · intro g hg hn
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact Finset.not_disjoint_iff.mpr ⟨d.point,Finset.mem_insert_self ..,d.loc 1⟩
    exact fun hd => hn (mem_del.mpr ⟨h.keep_sub hg,hd⟩)
  intro _
  refine ⟨_,h.present,h.tie_size,Finset.mem_insert_self ..,fun _ => h.one_of,?_⟩
  intro g hg hs
  obtain ⟨hg,ho⟩ := Finset.mem_inter.mp hg
  rcases h.one_of hg (hs (Finset.mem_insert_self ..)) with rfl|hh
  · exact h.outside (d.internal (subset_verts (Finset.mem_insert_self ..)
      (hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
  exact h.pair_red (hh ▸ ho)

lemma sound : (d.mooring e f w).Sound := h.refit.sound
end Over
end Dock
end Liu757

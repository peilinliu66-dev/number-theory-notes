module

public import OPL.Liu757.Straits

@[expose] public section

/-!
# The compressed pair: replacement cost and the last position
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

lemma no_hub (hg : g ∈ d.cabin e f w) : d.hub ∉ g := by
  rcases Finset.mem_insert.mp hg with rfl|hg'
  · simp [tie,point,hub,(h.not_rim 0).symm]
  exact d.no_hub (h.wk hg')

lemma no_t (hg : g ∈ d.cabin e f w) : d.t ∉ g := by
  rcases Finset.mem_insert.mp hg with rfl|hg'
  · simp [tie,t,point,(h.not_rim 4).symm]
  exact (h.miss hg').2

lemma thin (hi : i ∈ verts d.core) (hn : i ≠ d.point) : deg (d.cabin e f w) i ≤ 1 := by
  have hv : i ≠ w := fun he => h.outside (he ▸ hi)
  have hh : deg (d.cabin e f w) i = deg (d.keep e f) i := by
    rw [cabin,←Finset.singleton_union,deg_union (by simp [h.distinct]),deg_single]
    simp [tie,hn,hv]
  exact hh.le.trans ((deg_subset (show d.keep e f ⊆ d.land from Finset.sdiff_subset) i).trans
    (d.solo hi))

lemma given (hg : g ∈ d.land) : ∃ j ∈ d.cabin e f w, j ⊆ d.close g := by
  by_cases hk : g ∈ d.keep e f
  · exact ⟨g,Finset.mem_insert_of_mem hk,by rw [close,collapse,fuse_same (h.miss hk).2]⟩
  have hh : g ∈ ({e,f} : Family α) := by
    by_contra hh;exact hk (Finset.mem_sdiff.mpr ⟨hg,hh⟩)
  refine ⟨_,Finset.mem_insert_self ..,?_⟩
  rcases Finset.mem_insert.mp hh with rfl|hh
  · exact Finset.insert_subset h.xsin (Finset.singleton_subset_iff.mpr
      (d.into h.first_touch (h.not_rim 4)))
  rw [Finset.mem_singleton.mp hh]
  exact Finset.insert_subset h.ysin (Finset.singleton_subset_iff.mpr (d.into h.second_touch (h.not_rim 4)))

lemma original : ({e,f} : Family α) ⊆ d.land := Finset.insert_subset h.first.edge
  (Finset.singleton_subset_iff.mpr h.second.edge)

lemma small : (d.cabin e f w).card + 1 = d.land.card := by
  have ht := Finset.card_sdiff_add_card_eq_card h.original
  rw [Finset.card_pair h.diff] at ht
  rw [cabin,Finset.card_insert_of_notMem h.distinct,keep];omega

lemma expense : bill (d.tag e f) (d.cabin e f w) ≤ bill d.O d.land := by
  rw [cabin,←Finset.singleton_union,bill_add _ (by simp [h.distinct]),
    bill_agree (fun _ hi => h.label hi),bill,Finset.sum_singleton,fee_pair _ h.tie_size]
  have hi := bill_diff d.O h.original
  have hh := bill_lower d.O {e,f}
  rw [Finset.card_pair h.diff] at hh
  unfold keep;omega

lemma transit : Transit d (d.cabin e f w) (d.tag e f) := by
  refine ⟨?_,?_,?_,h.apart,fun _ => h.thin,fun _ => h.given,by have := h.small;omega,h.expense,
    Finset.subset_union_left,?_⟩
  · intro hh
    obtain ⟨g,hg,hi⟩ := mem_verts.mp hh
    exact h.no_hub hg hi
  · intro hh
    obtain ⟨g,hg,hi⟩ := mem_verts.mp hh
    exact h.no_t hg hi
  · intro x hx
    obtain ⟨g,hg,hx⟩ := mem_verts.mp hx
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact subset_verts (Finset.mem_sdiff.mp h.first.edge).1
        (Finset.insert_subset h.first.tip (Finset.singleton_subset_iff.mpr h.first_touch) hx)
    exact subset_verts (Finset.mem_sdiff.mp (h.wk hg)).1 hx
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl|hg
  · exact h.tie_size.ge
  exact d.src.large (Finset.mem_sdiff.mp (h.wk hg)).1

lemma ghost (U : Finset α) : (pos (d.wake f w) U).card ≤ 1 := by
  rw [pos_left,wake,Finset.sum_singleton]
  refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
  have hh := d.src.admiss.size f (Finset.mem_sdiff.mp h.second.edge).1
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.not_rim 4,h.second_touch⟩),
    Finset.card_erase_of_mem h.second.tip]
  omega

end Over
end Dock
end Liu757

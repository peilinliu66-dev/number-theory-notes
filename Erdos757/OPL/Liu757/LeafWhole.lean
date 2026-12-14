module

public import OPL.Liu757.LeafNative

@[expose] public section

/-!
# The leaf comparison is itself a single piece
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a b : Frame α} {u v i l : α}


namespace Leaf

variable (h : Leaf O E a e f x y z)
include h


lemma retained (hr : Reduces (brush E a e f x y z) P) : {z,x,y} ∈ total P := by
  by_contra hn
  have hq := h.old_cost hr
  have hh := h.paid_gap hr hn
  have hb := hr.toPacking.foreign_le (h.no_bar hr hn)
  rw [Finset.card_pair h.ene] at hb
  have ht := h.arms_rate
  rw [h.no_bar hr hn,←partition] at hq
  have ha := h.amend.abroad h.risk.toChallenge hr
  have := h.risk.cost
  rcases (native E a.int P).eq_empty_or_nonempty with h0|h1
  · rw [h0,Finset.sum_empty] at hq
    omega
  have := h.home hr h1
  omega

lemma unique_foreign (hr : Reduces (brush E a e f x y z) P) (hd : D ∈ P)
    (hb : {z,x,y} ∈ D) : foreign E a.int P = {D} := by
  have ha : {{z,x,y},e,f} ⊆ D := by
    apply Finset.insert_subset hb
    intro g hg
    have hv : ¬Disjoint g (verts D) := by
      rcases Finset.mem_insert.mp hg with rfl|hg
      · exact Finset.not_disjoint_iff.mpr ⟨x,h.xe,subset_verts hb (by simp)⟩
      · rw [Finset.mem_singleton.mp hg]
        exact Finset.not_disjoint_iff.mpr ⟨y,h.flip.xe,subset_verts hb (by simp)⟩
    have hl := hr.toPacking.inherited (Finset.singleton_subset_iff.mpr hd)
      (h.keeps hr hg) (by simpa using hv)
    simpa using hl
  apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr (mem_foreign.mpr
    ⟨hd,fun hv => h.outside (hv hb)⟩))
  intro F hf
  obtain ⟨g,hg⟩ := foreign_row (h.has_bar hr (h.retained hr)) hf
  apply Finset.mem_singleton.mpr
  by_contra hh
  exact Finset.disjoint_left.mp (hr.toPacking.edges (mem_foreign.mp hf).1 hd hh)
    (Finset.mem_inter.mp hg).1 (ha (Finset.mem_inter.mp hg).2)

lemma incompatible (hs : D ⊆ brush E a e f x y z) (hb : {z,x,y} ∈ D) :
    ¬PairCompatible D := by
  intro hpc
  obtain ⟨T,hT,hz,hx⟩ := hpc z (subset_verts hb (by simp)) x (subset_verts hb (by simp))
  have hk : IsTransversal D (T.erase z) := by
    intro g hg
    by_cases hh : z ∈ g
    · rw [h.cap_leaf (hs hg) hh]
      exact ⟨x,Finset.mem_inter.mpr ⟨by simp,Finset.mem_erase.mpr ⟨h.toe_x.symm,hx⟩⟩⟩
    obtain ⟨w,hw⟩ := hT.1 g hg
    obtain ⟨hwg,hwT⟩ := Finset.mem_inter.mp hw
    exact ⟨w,Finset.mem_inter.mpr ⟨hwg,Finset.mem_erase.mpr ⟨fun he => hh (he ▸ hwg),hwT⟩⟩⟩
  exact (Finset.card_erase_lt_of_mem hz).not_ge (hT.2 ▸ tau_le hk)

lemma charge (hr : Reduces (brush E a e f x y z) P) :
    (∑ D ∈ foreign E a.int P, residual E O a.int D) ≤ 2 := by
  obtain ⟨D,hd,hb⟩ := mem_total.mp (h.retained hr)
  have hs := (sub_total hd).trans hr.sub
  have he := (h.amend.good h.risk.toChallenge hs (hr.piece D hd)).bound.resolve_right
    (fun hh => h.incompatible hs hb hh.2.2)
  have ht := h.amend.transfer hs
  have hm := layout_change (chosen O D).1 ht.support ht.degrees
  rw [h.unique_foreign hr hd hb,Finset.sum_singleton,residual,norm]
  unfold excess L at he
  omega

lemma ledger (hr : Reduces (brush E a e f x y z) P) :
    native E a.int P = ∅ ∧ missingRows E a.int P = ∅ ∧ pot O E = 2 ∧
      (verts (total P)).card + 4 = (verts E).card := by
  have hq := h.old_cost hr
  rw [←partition] at hq
  have := h.risk.cost
  have := h.area_gap hr
  have := h.charge hr
  have := h.toll_bar hr (h.retained hr)
  rcases (native E a.int P).eq_empty_or_nonempty with he|hn
  · rw [he,Finset.sum_empty] at hq
    exact ⟨he,Finset.card_eq_zero.mp (by omega),by omega,by omega⟩
  have := h.home hr hn
  omega

lemma whole : Piece (brush E a e f x y z) ∧ pot O E = 2 ∧
    (verts (brush E a e f x y z)).card + 4 = (verts E).card := by
  obtain ⟨P,hr⟩ := h.clean.reduce
  obtain ⟨ho,hm,hcost,hv⟩ := h.ledger hr
  obtain ⟨D,hd,hb⟩ := mem_total.mp (h.retained hr)
  have hh : P = {D} := by rw [←foreign_native E a.int P,h.unique_foreign hr hd hb,ho,
    Finset.union_empty]
  have ht : brush E a e f x y z = total P :=
    Finset.Subset.antisymm (Finset.union_subset (Finset.sdiff_eq_empty_iff_subset.mp hm)
      (Finset.insert_subset (h.retained hr) (h.keeps hr))) hr.sub
  rw [ht]
  exact ⟨by simpa [hh] using hr.piece D hd,hcost,hv⟩

end Leaf

end Liu757

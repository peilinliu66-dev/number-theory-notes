module

public import OPL.Liu757.ExactLedger

@[expose] public section

/-!
# At least one lost contact on the exceptional replacement piece
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a b : Frame α} {u v i l : α}


lemma Available.splice (hx : Available E x) (hy : Available E y)
    (hx' : x ∉ U) (hy' : y ∈ U) (h : ∀ f ∈ E, f ⊆ U ∨ Disjoint f U) :
    Compatible E x y := by
  obtain ⟨T,ht,hx⟩ := hx
  obtain ⟨V,hv,hy⟩ := hy
  have cross (T V : Finset α) (ht : Minimum E T) (hv : Minimum E V) :
      IsTransversal E ((T \ U) ∪ (V ∩ U)) := by
    intro f hf
    rcases h f hf with hin|hout
    · obtain ⟨z,hz⟩ := hv.1 f hf
      obtain ⟨hz,hz'⟩ := Finset.mem_inter.mp hz
      exact ⟨z,Finset.mem_inter.mpr ⟨hz,Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨hz',hin hz⟩)⟩⟩
    obtain ⟨z,hz⟩ := ht.1 f hf
    obtain ⟨hz,hz'⟩ := Finset.mem_inter.mp hz
    exact ⟨z,Finset.mem_inter.mpr ⟨hz,Finset.mem_union_left _
      (Finset.mem_sdiff.mpr ⟨hz',Finset.disjoint_left.mp hout hz⟩)⟩⟩
  have hh := (tau_le (cross V T hv ht)).trans (Finset.card_union_le ..)
  have := Finset.card_sdiff_add_card_inter T U
  have := Finset.card_sdiff_add_card_inter V U
  have := ht.2
  have := hv.2
  exact ⟨_,optimal (cross T V ht hv) ((Finset.card_union_le ..).trans (by omega)),
    Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hx'⟩),
    Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy,hy'⟩)⟩

lemma Good.norm_debit (h : Good O F) (htr : Transfer E O F V) :
    Liu757.norm E O F V ≤ score E (layout O F) + (2 : ℤ) ∨
    Liu757.norm E O F V + (pos E V).card ≤ score E (layout O F) + (4 : ℤ) + (pos F V).card := by
  rcases h.bound with h'|⟨hp,hl,_⟩
  · left
    have hh := layout_change (chosen O F).1 htr.support htr.degrees
    unfold Liu757.norm
    unfold excess L at h'
    omega
  right
  unfold Liu757.norm
  omega

namespace Knot
variable (h : Knot O E a B b e i l)
include h

lemma bypass (hf : F ⊆ tether E a b i B e l) (hp : pendant B e l ∈ F) :
    0 < (pos (del B b.int \ F) (verts F)).card := by
  by_contra! hn
  have hi : i ∉ verts F := fun hx => (Finset.mem_sdiff.mp
    (h.whole (verts_mono hf hx))).2 h.center
  have hl : l ∈ verts F := subset_verts hp (Finset.mem_insert_self ..)
  have hq := h.exterior (h.onB.ends h.outer) (Finset.disjoint_left.mp b.disj h.outer)
  have hc : ∀ f ∈ del B b.int, f ⊆ verts F ∨ Disjoint f (verts F) := by
    intro f hg
    by_cases hh : f ∈ F
    · exact .inl (subset_verts hh)
    right
    apply Finset.disjoint_left.mpr
    intro x hx hv
    exact (Finset.card_pos.mpr (show (pos (del B b.int \ F) (verts F)).Nonempty from
      ⟨(f,x),mem_pos.mpr ⟨Finset.mem_sdiff.mpr ⟨hg,hh⟩,hv,hx⟩⟩)).not_ge hn
  obtain ⟨T,ht,hit,hlt⟩ := h.liveG.splice hq hi hl hc
  exact Finset.disjoint_left.mp (h.through ht hit) hlt (Finset.mem_insert_self ..)

lemma dominant (hf : F ⊆ tether E a b i B e l) (V : Finset α) :
    (pos (del B b.int \ F) V).card + (pos F V).card ≤ (pos E V).card := by
  have hs : (del B b.int \ F) ∪ F ⊆ del B b.int ∪ {pendant B e l} := by
    rw [tether,h.cut_eq] at hf
    exact Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_left)
      (hf.trans (Finset.union_subset_union (del_subset ..) (Finset.Subset.refl _)))
  rw [←pos_add_edges V Finset.sdiff_disjoint]
  apply (Finset.card_le_card (pos_mono hs (Finset.Subset.refl _))).trans
  have h₁ := pos_union_le (del B b.int) {pendant B e l} V
  have h₂ := pos_diff h.smallsub V
  have h₃ := pos_change (F := {pendant B e l}) (E := E \ del B b.int)
    (V := V) (fun _ _ => h.fund)
  omega

lemma junction (hf : F ⊆ tether E a b i B e l) (hp : Piece F) :
    residual E (patchLabel O E (socket a b i) e) (socket a b i) F ≤ 2 ∨
      residual E (patchLabel O E (socket a b i) e) (socket a b i) F +
        (pos (del B b.int \ F) (verts F)).card ≤ 4 := by
  have hd : Disjoint (verts F) (socket a b i) :=
    Finset.sdiff_disjoint.mono_left ((verts_mono hf).trans h.whole)
  have hk := (h.amend.good h.ch hf hp).norm_debit (h.amend.transfer hf)
  have := h.dominant hf (verts F)
  rw [Finset.sdiff_eq_self_of_disjoint hd] at hk
  rw [residual,Finset.sdiff_eq_self_of_disjoint hd]
  omega

lemma paid (hr : Reduces (tether E a b i B e l) P) :
    (∑ F ∈ foreign E (socket a b i) P,
      residual E (patchLabel O E (socket a b i) e) (socket a b i) F) ≤ 3 := by
  have hN := h.pend_new hr
  have hh := hr.special hN (by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx,Finset.mem_singleton.mp hy]
    exact Finset.not_disjoint_iff.mpr ⟨l,Finset.mem_insert_self ..,Finset.mem_insert_self ..⟩)
  have ht := Finset.sum_le_sum (s := foreign E (socket a b i) P)
    (f := fun F => residual E (patchLabel O E (socket a b i) e) (socket a b i) F)
    (g := fun _ => (3 : ℤ)) (by
      intro F hf
      obtain ⟨hf,hn⟩ := mem_foreign.mp hf
      obtain ⟨g,hg,hg'⟩ := Finset.not_subset.mp hn
      have hgf : g ∈ newRows E (socket a b i) P :=
        Finset.mem_sdiff.mpr ⟨sub_total hf hg,hg'⟩
      rw [hN] at hgf
      have hp : pendant B e l ∈ F := (Finset.mem_singleton.mp hgf) ▸ hg
      have hs := (sub_total hf).trans hr.sub
      have := h.junction hs (hr.piece _ hf)
      have := h.bypass hs hp
      omega)
  simp only [Finset.sum_const,nsmul_eq_mul] at ht
  omega

end Knot

end Liu757

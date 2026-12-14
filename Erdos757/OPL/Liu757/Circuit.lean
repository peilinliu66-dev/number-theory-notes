module

public import OPL.Liu757.Wick

@[expose] public section

/-!
# Gap-one circuits after unmarking: existence and uniqueness
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


def Sparse (H : Family α) : Prop := ∀ D ⊆ H, D.Nonempty → D.card + 2 ≤ (verts D).card

structure GapCircuit (H C : Family α) : Prop where
  sub : C ⊆ H
  ne : C.Nonempty
  low : (verts C).card ≤ C.card + 1
  proper : ∀ D ⊂ C, D.Nonempty → D.card + 2 ≤ (verts D).card

theorem extract_circuit (hn : ¬Sparse H) : ∃ C, GapCircuit H C := by
  classical
  unfold Sparse at hn
  push Not at hn
  obtain ⟨D,hd,hne,hv⟩ := hn
  let P := H.powerset.filter fun D => D.Nonempty ∧ (verts D).card ≤ D.card + 1
  have hp : D ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hd,hne,by omega⟩
  obtain ⟨C,hc,hmin⟩ := Finset.exists_min_image P Finset.card ⟨D,hp⟩
  obtain ⟨hc,hn,hh⟩ := Finset.mem_filter.mp hc
  have hsub := Finset.mem_powerset.mp hc
  refine ⟨C,hsub,hn,hh,?_⟩
  intro B hb hnb
  by_contra! hv'
  exact (Finset.card_lt_card hb).not_ge (hmin B (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hb.1.trans hsub),hnb,by omega⟩))

lemma GapCircuit.mono (h : GapCircuit H C) (hs : H ⊆ E) : GapCircuit E C :=
  ⟨h.sub.trans hs,h.ne,h.low,h.proper⟩

lemma GapCircuit.collapse (h : GapCircuit H C) (k : GapCircuit H D) (hs : D ⊆ C) : D = C := by
  by_contra hn
  have := h.proper D ⟨hs,fun h => hn (Finset.Subset.antisymm hs h)⟩ k.ne
  have := k.low
  omega

namespace Glow
variable (h : Glow O E Q Z)
include h

lemma gap (hs : D ⊆ E ∩ O) (hn : D.Nonempty) : D.card + 1 ≤ (verts D).card := by
  have hm : D.erase Z ⊆ E ∩ Q := by
    intro e he
    obtain ⟨hne,he⟩ := Finset.mem_erase.mp he
    obtain ⟨he,ho⟩ := Finset.mem_inter.mp (hs he)
    exact Finset.mem_inter.mpr ⟨he,h.tagged ho hne⟩
  rcases (D.erase Z).eq_empty_or_nonempty with h0|h0
  · obtain ⟨e,he⟩ := hn
    have := h.lin.card3 e (hs he)
    have := Finset.card_le_card (subset_verts he)
    have : D ⊆ {Z} := by
      intro g hg
      rw [Finset.mem_singleton]
      by_contra hu
      have hk := Finset.mem_erase.mpr ⟨hu,hg⟩
      rw [h0] at hk
      simp at hk
    have := Finset.card_le_card this
    rw [Finset.card_singleton] at this
    omega
  have := h.admiss.ordinary.gap _ hm h0
  have := Finset.card_le_card (verts_mono (Finset.erase_subset Z D))
  by_cases hz : Z ∈ D
  · have := Finset.card_erase_add_one hz;omega
  rw [Finset.erase_eq_of_notMem hz] at *
  omega

lemma distinguished (hc : GapCircuit (E ∩ O) C) : Z ∈ C := by
  by_contra hn
  have hm : C ⊆ E ∩ Q := by
    intro e he
    obtain ⟨he',ho⟩ := Finset.mem_inter.mp (hc.sub he)
    exact Finset.mem_inter.mpr ⟨he',h.tagged ho (fun hh => hn (hh ▸ he))⟩
  have := h.admiss.ordinary.gap _ hm hc.ne
  have := hc.low
  omega

lemma unique (hc : GapCircuit (E ∩ O) C) (hd : GapCircuit (E ∩ O) D) : C = D := by
  by_contra hn
  have hne : (C ∩ D).Nonempty :=
    ⟨Z,Finset.mem_inter.mpr ⟨h.distinguished hc,h.distinguished hd⟩⟩
  have hh : C ∩ D ⊂ C :=
    ⟨Finset.inter_subset_left,fun hs => hn (hd.collapse hc (hs.trans Finset.inter_subset_right))⟩
  have h0 := hc.proper _ hh hne
  have h1 := h.gap (Finset.union_subset hc.sub hd.sub) (hc.ne.mono Finset.subset_union_left)
  rw [verts_union] at h1
  have h2 := Finset.card_le_card (show verts (C ∩ D) ⊆ verts C ∩ verts D from
    Finset.subset_inter (verts_mono Finset.inter_subset_left) (verts_mono Finset.inter_subset_right))
  have := Finset.card_union_add_card_inter C D
  have := Finset.card_union_add_card_inter (verts C) (verts D)
  have := hc.low
  have := hd.low
  omega

end Glow
end Liu757

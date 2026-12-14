module

public import OPL.Liu757.RailClip

@[expose] public section

/-!
# Tight pairs, and transport through a tight exterior
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


lemma SpanWitness.small (hs : SpanWitness B U D) : railRank B (arena U D) ≤ railRank B U := by
  rw [hs.value]
  simpa [rankBill,arena,Finset.union_assoc] using rail_le hs.sub (arena U D)

lemma SpanWitness.twostat (hs : SpanWitness B U D) (hr : railRank B U = 2) :
    (arena U D).card = D.card + 2 := by
  rw [hs.value,rankBill] at hr
  unfold arena
  omega

lemma SpanWitness.restrict (hs : SpanWitness B U D) (hq : InQ B)
    (hr : railRank B U = 2) (hh : SpanWitness B I K) (hn : ¬ U ⊆ arena I K) :
    (arena U D ∩ arena I K).card ≤ 1 := by
  have hne : ¬ arena U D ⊆ arena I K := fun hh => hn (Finset.subset_union_left.trans hh)
  by_contra! hlt
  have hcard := hs.twostat hr
  have hs' : (D ∩ K).card + 2 ≤ (arena U D ∩ arena I K).card := by
    rcases (D ∩ K).eq_empty_or_nonempty with h|h
    · rw [h,Finset.card_empty];omega
    exact (hq.gap _ (Finset.inter_subset_left.trans hs.sub) h).trans
      (Finset.card_le_card (Finset.subset_inter
        ((verts_mono Finset.inter_subset_left).trans Finset.subset_union_right)
        ((verts_mono Finset.inter_subset_right).trans Finset.subset_union_right)))
  have h₁ := Finset.card_sdiff_add_card_inter (arena U D) (arena I K)
  have h₂ := Finset.card_sdiff_add_card_inter D K
  have hs'' : D ⊆ K := hh.engulf hs.sub ((Finset.card_le_card
    (Finset.sdiff_subset_sdiff (show verts D ⊆ arena U D from Finset.subset_union_right)
      (Finset.Subset.refl (arena I K)))).trans (by omega))
  have ho : D ∩ K = D := Finset.inter_eq_left.mpr hs''
  exact hne (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by rw [ho] at hs';omega)))

lemma SpanWitness.pair_in (hs : SpanWitness B U D) (hq : InQ B)
    (hr : railRank B U = 2) (hh : SpanWitness B I K) (hn : ¬ U ⊆ arena I K)
    (hv : V ⊆ U) (ht : V.card = 2) : ¬ V ⊆ arena I K := by
  intro h'
  have hc := (Finset.card_le_card (Finset.subset_inter
    (hv.trans Finset.subset_union_left : V ⊆ arena U D) h')).trans (hs.restrict hq hr hh hn)
  omega

lemma SpanWitness.low (hs : SpanWitness B U D) (hq : InQ B)
    (hr : railRank B U = 2) (hh : SpanWitness B I K) (hn : ¬ U ⊆ arena I K) :
    Disjoint D K := by
  by_contra hnd
  have hv : verts (D ∩ K) ⊆ arena U D ∩ arena I K := Finset.subset_inter
    ((verts_mono Finset.inter_subset_left).trans Finset.subset_union_right)
    ((verts_mono Finset.inter_subset_right).trans Finset.subset_union_right)
  have h₁ := (hq.gap _ (Finset.inter_subset_left.trans hs.sub)
    (Finset.not_disjoint_iff_nonempty_inter.mp hnd)).trans
    ((Finset.card_le_card hv).trans (hs.restrict hq hr hh hn))
  omega
end Liu757

module

public import OPL.Liu757.Swells

@[expose] public section

/-!
# Endpoint closure and two-sided prices on the opposition circle
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


lemma SpanWitness.join (h : SpanWitness B I D) (hq : InQ B)
    (hc : railRank B (U ∪ V) ≤ 2) (hu : U ⊆ arena I D) (ht : U.card = 2) :
    V ⊆ arena I D := by
  obtain ⟨K,hk⟩ := rail_exists B (U ∪ V)
  have hb := (rail_pair hq ht).ge.trans (rail_mono B
    (show U ⊆ U ∪ V from Finset.subset_union_left))
  by_contra hn
  exact hk.pair_in hq (le_antisymm hc hb) h (fun h' =>
    hn (Finset.subset_union_right.trans h')) Finset.subset_union_left ht hu

lemma rail_walk (hq : InQ B) (ht : U.card = 2)
    (hu : U ⊆ I) (hv : Z ⊆ I ∪ V) :
    railRank B Z + 2 ≤ railRank B I + railRank B (U ∪ V) := by
  have h := rail_both B
    (hv.trans (Finset.union_subset_union (Finset.Subset.refl I)
      (show V ⊆ U ∪ V from Finset.subset_union_right))) hu Finset.subset_union_left
  rwa [rail_pair hq ht] at h

lemma rail_across (_h : InQ B) (hu : U.card = 2)
    (hv : V.card = 2) (hd : ¬ Disjoint U V) : railRank B (U ∪ V) ≤ 3 := by
  have ha := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hd)
  have := rail_small B (U ∪ V)
  have := Finset.card_union_add_card_inter U V
  omega

lemma rail_pairwise (B : Family α) (hu : U.card = 2)
    (hv : V.card = 2) : railRank B (U ∪ V) ≤ 4 := by
  have := rail_small B (U ∪ V)
  have := Finset.card_union_le U V
  omega

namespace Wave
variable (a' : Wave B U V)
include a'

lemma rev : Wave B V U := by
  rcases a' with h|h
  · left; rwa [Finset.union_comm]
  exact .inr h.rev

lemma three : railRank B (U ∪ V) ≤ 3 := by
  rcases a' with h|h
  · omega
  obtain ⟨F,hf,hg⟩ := h.both
  have h := rail_le hf.sub (U ∪ V)
  rw [rankBill,Finset.union_eq_right.mpr (Finset.union_subset hf.input hf.out)] at h
  have hh := Finset.card_sdiff_add_card_eq_card hf.input
  have := hg.two;have := hf.bill
  omega

lemma jump (hr : 2 < railRank B (U ∪ V)) :
    ∃ F, Jumper B U V F ∧ Jumper B V U F :=
  (a'.resolve_left (not_le.mpr hr)).both

lemma center (b' : Wave B W T) (hq : InQ B)
    (hs : SpanWitness B I D) (hu : U ⊆ arena I D) (hw : W ⊆ arena I D)
    (hu' : U.card = 2) (hw' : W.card = 2) (hv : V.card = 2) (ht : T.card = 2)
    (he : U ≠ W) (hm : railRank B (V ∪ T) ≤ 2) :
    V ∪ T ⊆ arena I D := by
  by_cases h₁ : railRank B (U ∪ V) ≤ 2
  · have h := hs.join hq h₁ hu hu'
    exact Finset.union_subset h (hs.join hq hm h hv)
  by_cases h₂ : railRank B (W ∪ T) ≤ 2
  · have h := hs.join hq h₂ hw hw'
    rw [Finset.union_comm] at hm
    exact Finset.union_subset (hs.join hq hm h ht) h
  obtain ⟨F,hf,hf'⟩ := a'.jump (not_le.mp h₁)
  obtain ⟨G,hg,hg'⟩ := b'.jump (not_le.mp h₂)
  have hmin := (rail_pair hq hv).ge.trans
    (rail_mono B (show V ⊆ V ∪ T from Finset.subset_union_left))
  exact Jumper.transmit hq hf hf' hg hg' hs hu hw he (le_antisymm hm hmin)
    (not_le.mp h₁) (not_le.mp h₂)

lemma middle (b' : Wave B W V) (hq : InQ B)
    (hs : SpanWitness B I D) (hu : U ⊆ arena I D) (hw : W ⊆ arena I D)
    (hu' : U.card = 2) (hw' : W.card = 2) (hv : V.card = 2)
    (he : U ≠ W) : V ⊆ arena I D := by
  have h := a'.center b' hq hs hu hw hu' hw' hv hv he
    (by simpa using (rail_pair hq hv).le)
  exact Finset.subset_union_left.trans h

lemma tension (b' : Wave B W T) (hq : InQ B)
    (hu' : 2 < railRank B (U ∪ V)) (hw' : 2 < railRank B (W ∪ T))
    (hu : U ⊆ I) (hv : V ⊆ Z) (hw : W ⊆ I) (ht : T ⊆ Z) (hne : U ≠ W) :
    railRank B (I ∪ Z) + 2 ≤ railRank B I + railRank B Z := by
  obtain ⟨F,hf,hf'⟩ := a'.jump hu'
  obtain ⟨G,hg,hg'⟩ := b'.jump hw'
  exact hf.tension hf' hg hg' hq hu hv hw ht hne

end Wave
end Liu757

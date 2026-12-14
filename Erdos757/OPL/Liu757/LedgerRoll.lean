module

public import OPL.Liu757.Separated
public import OPL.Liu757.Atom

@[expose] public section

/-!
# A restoration account shared by merged wheels and fans
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


/-- G stores any lost exterior positions not represented in the current family. -/
def tally (M G C D : Family α) : ℕ := (outer M C D).card + (pos G (verts D \ verts C)).card

noncomputable def debit (Q M G C D : Family α) : ℤ := 6 * pot Q D - 2 * tally M G C D

lemma Packing.tally_bound (hp : Packing P) (M G C : Family α) :
    ∑ D ∈ P, tally M G C D ≤
    (pos (M \ total P) (verts (total P) \ verts C)).card + (pos G (verts (total P))).card := by
  simp only [tally,Finset.sum_add_distrib]
  refine Nat.add_le_add (hp.outerLe M C) (le_trans ?_ (show ∑ D ∈ P, (pos G (verts D)).card =
    (pos G (verts (total P))).card from ?_).le)
  · exact Finset.sum_le_sum fun D _ =>
      Finset.card_le_card (pos_mono (Finset.Subset.refl _) Finset.sdiff_subset)
  rw [pos_sum hp.disj]
  congr 2
  ext i
  simp [mem_verts,mem_total]
  aesop

lemma erasing_bound (hm : Admiss Q M) (hA : verts A ⊆ verts C) (P : Collection α) :
    (pos (M \ total P) (verts (total P) \ verts C)).card ≤ 3 * ((M \ A) \ total P).card := by
  refine le_trans ?_ ((hm.mono (show (M \ A) \ total P ⊆ M from
    Finset.sdiff_subset.trans Finset.sdiff_subset)).pos_bound (verts (total P) \ verts C))
  apply Finset.card_le_card
  intro p hp
  obtain ⟨he,hi,hx⟩ := mem_pos.mp hp
  obtain ⟨he,hne⟩ := Finset.mem_sdiff.mp he
  exact mem_pos.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨he,
    fun hh => (Finset.mem_sdiff.mp hi).2 (hA (subset_verts hh hx))⟩,hne⟩,hi,hx⟩

lemma Reduces.account (hp : Reduces M P) (Q G C : Family α) :
    6 * Liu757.pot Q M + 6 * (bill Q (M \ total P) : ℤ) + 12 * (verts M \ verts (total P)).card ≤
    (∑ D ∈ P, debit Q M G C D) + 2 * (pos (M \ total P) (verts (total P) \ verts C)).card +
        2 * (pos G (verts (total P))).card := by
  simp only [debit,Finset.sum_sub_distrib,←Finset.mul_sum,←Nat.cast_sum,hp.pot]
  have := hp.toPacking.tally_bound M G C
  omega

/-- A scored block either receives actual exterior positions or uses a specified
exceptional internal point. In the latter case at most one block can escape. -/
def migrants (M G C : Family α) (I : Finset α) : Prop :=
  Disjoint I (verts C) ∧ 19 ≤ (pos M I).card + (pos G I).card

lemma roll_score (hs : D ⊆ M) (H : Family α) (hg : Layout Q D H)
    (hm : ∀ I ∈ H, 0 < credit D I ∧ migrants M G C I) :
    3 * score D H ≤ 2 * tally M G C D := by
  have hh : ∀ I ∈ H, 3 * credit D I ≤
      2 * ((pos (M \ D) I).card + (pos G I).card) := by
    intro I hi
    obtain ⟨hc,_,ha⟩ := hm I hi
    have := pos_diff hs I
    have := (hg.fits I hi).max_credit
    unfold credit at *
    omega
  have hs' : ∀ I ∈ H, I ⊆ verts D \ verts C := fun I hi i hx =>
    Finset.mem_sdiff.mpr ⟨(hg.fits _ hi).sub hx,Finset.disjoint_left.mp (hm I hi).2.1 hx⟩
  have hh' := Finset.sum_le_sum hh
  rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_add_distrib] at hh'
  exact hh'.trans (Nat.mul_le_mul_left _ (Nat.add_le_add
    (pos_sum_le hg.disj _ hs') (pos_sum_le hg.disj _ hs')))

lemma clean_debit (hs : D ⊆ M) (hm : ∀ I, Scored Q D I → migrants M G C I)
    (hg : Good Q D) (he : ¬ PairCompatible D) : debit Q M G C D ≤ 6 := by
  have hh := roll_score (G:=G) (C:=C) hs (layout Q D) (chosen Q D).1
    (fun I hi => ⟨(chosen_scored hi).2,hm I (chosen_scored hi)⟩)
  change 3 * L Q D ≤ _ at hh
  have := hg.bound.resolve_right (fun hh => he hh.2.2)
  unfold debit excess at *
  omega

lemma hinge_debit (hs : D ⊆ M) (hm : ∀ I, Scored Q D I → x ∈ I ∨ migrants M G C I)
    (hg : Good Q D) : debit Q M G C D ≤ 12 := by
  by_cases h0 : L Q D = 0
  · rcases hg.bound with hh|hh <;> unfold debit <;> unfold excess at * <;> omega
  have hb := hg.bound.resolve_right (fun hh => h0 hh.2.1)
  by_cases hh : ∃ I ∈ layout Q D, x ∈ I
  · obtain ⟨I,hi,hx⟩ := hh
    have hm' : ∀ J ∈ (layout Q D).erase I, 0 < credit D J ∧ migrants M G C J := by
      intro J hj
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
      exact ⟨(chosen_scored hj).2,(hm _ (chosen_scored hj)).resolve_left (fun h' =>
        Finset.disjoint_left.mp ((chosen Q D).1.disj hj hi hne) h' hx)⟩
    have hr := roll_score hs _ ((chosen Q D).1.mono (Finset.erase_subset ..)) hm'
    have he := Finset.add_sum_erase (layout Q D) (credit D) hi
    have hu := (chosen_scored hi).1.max_credit
    unfold debit; unfold excess L score at *
    omega
  have hr := roll_score (G:=G) (C:=C) hs (layout Q D) (chosen Q D).1
    (fun I hi => ⟨(chosen_scored hi).2,(hm I (chosen_scored hi)).resolve_left
      (fun hx => hh ⟨I,hi,hx⟩)⟩)
  unfold debit; unfold excess L score at *
  omega

end Liu757

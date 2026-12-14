module

public import OPL.Liu757.Parade

@[expose] public section

/-!
# A ghost on a genuine pair makes the exterior two-thirds inequality strict
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


structure Spike (Q M G C : Family α) (f : Finset α) : Prop where
  red : f ∉ Q
  tip : ∃ i ∈ f, i ∉ verts C ∧ i ∈ verts G

lemma spike_roll (hs : D ⊆ M) (hf : f ∈ D) (hk : Spike Q M G C f) (hh : Layout Q D H)
    (hm : ∀ I ∈ H, 0 < credit D I ∧ migrants M G C I) :
    3 * score D H < 2 * tally M G C D := by
  obtain ⟨i,hi,hi',hg⟩ := hk.tip
  have hlocal : ∀ I ∈ H, 3 * credit D I ≤
      2 * ((pos (M \ D) I).card + (pos G I).card) := by
    intro I hI
    obtain ⟨hc,_,ha⟩ := hm I hI
    have := pos_diff hs I
    have := (hh.fits I hI).max_credit
    unfold credit at *
    omega
  have ht : ∀ I ∈ H, I ⊆ verts D \ verts C := fun I hI j hj =>
    Finset.mem_sdiff.mpr ⟨(hh.fits _ hI).sub hj,Finset.disjoint_left.mp (hm I hI).2.1 hj⟩
  have he := pos_sum_le hh.disj (M \ D) ht
  have hg' := pos_sum_le hh.disj G ht
  simp only [id] at he hg'
  unfold score tally outer
  by_cases h1 : ∃ I ∈ H, i ∈ I
  · obtain ⟨I,hI,hiI⟩ := h1
    have hne : credit D I ≠ 2 := by
      obtain ⟨b,hon,rfl⟩ := (hh.fits _ hI).frame
      exact Fleet.not_intact hon hk.red hf hi hiI
    have hstrict : 3 * credit D I < 2 * ((pos (M \ D) I).card + (pos G I).card) := by
      have := (hm I hI).1
      have := (hh.fits I hI).max_credit
      have := hlocal I hI
      omega
    have ht' := Finset.sum_lt_sum hlocal ⟨I,hI,hstrict⟩
    rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib] at ht'
    omega
  have hs' : pos G (H.biUnion id) ⊂ pos G (verts D \ verts C) := by
    refine ⟨pos_mono (Finset.Subset.refl _) (Finset.biUnion_subset.mpr ht),?_⟩
    intro h
    obtain ⟨g,hg,hig⟩ := mem_verts.mp hg
    have hi' := (mem_pos.mp (h ((mem_pos (p:=(g,i))).mpr
      ⟨hg,Finset.mem_sdiff.mpr ⟨subset_verts hf hi,hi'⟩,hig⟩))).2.1
    exact h1 (Finset.mem_biUnion.mp hi')
  have hs'' := Finset.card_lt_card hs'
  have hu := pos_sum hh.disj G
  have ht' := Finset.sum_le_sum hlocal
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib] at ht'
  change ∑ B ∈ H, (pos G B).card = (pos G (H.biUnion id)).card at hu
  omega

end Liu757


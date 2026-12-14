module

public import OPL.Liu757.RefitWeight

@[expose] public section

/-!
# A jumper cannot enter a one-point pocket disjoint from its opposite terminal
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


lemma Jumper.escape (h : Jumper B U V F) (hi : ¬ Disjoint U I)
    (hv : Disjoint V I) (x : α) (hp : ∀ g ∈ B, ¬ Disjoint g I → g ⊆ insert x I) : False := by
  let D := Inc F I
  have hs : D ⊆ F := Finset.filter_subset _ _
  have hn : D.Nonempty := by
    obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp hi
    obtain ⟨e,he,hi'⟩ := mem_verts.mp (h.input hi)
    exact ⟨e,mem_inc.mpr ⟨he,Finset.not_disjoint_iff.mpr ⟨i,hi',hj⟩⟩⟩
  have hss : F \ D ⊂ F := by
    refine ⟨Finset.sdiff_subset,fun hh => ?_⟩
    obtain ⟨e,he⟩ := hn
    exact (Finset.mem_sdiff.mp (hh (hs he))).2 he
  have hq := h.split _ hss
  have hsize : D.card < (verts D \ U).card := by
    by_cases ht : F ⊆ D
    · rw [Finset.Subset.antisymm hs ht,h.bill];omega
    exact h.proper _ ⟨hs,ht⟩ hn
  let A := (verts D \ U).erase x
  let T := verts (F \ D) \ (U ∪ V)
  have hI : A ⊆ I := by
    intro i hi
    obtain ⟨hx,hg⟩ := Finset.mem_erase.mp hi
    obtain ⟨e,he,hie⟩ := mem_verts.mp (Finset.mem_sdiff.mp hg).1
    exact (Finset.mem_insert.mp (hp e (h.sub (hs he)) (mem_inc.mp he).2 hie)).resolve_left hx
  have hoff : Disjoint A T := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨e,he,hie⟩ := mem_verts.mp (Finset.mem_sdiff.mp hj).1
    obtain ⟨he,hout⟩ := Finset.mem_sdiff.mp he
    exact hout (mem_inc.mpr ⟨he,Finset.not_disjoint_iff.mpr ⟨i,hie,hI hi⟩⟩)
  have hsub : A ∪ T ⊆ verts F \ (U ∪ V) := by
    apply Finset.union_subset _ (Finset.sdiff_subset_sdiff (verts_mono Finset.sdiff_subset) (Finset.Subset.refl _))
    intro i hi
    obtain ⟨hd,hu⟩ := Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hi)
    exact Finset.mem_sdiff.mpr ⟨verts_mono hs hd,fun hh => Finset.disjoint_right.mp hv
      (hI hi) ((Finset.mem_union.mp hh).resolve_left hu)⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hoff] at hcard
  have hx : (verts D \ U).card ≤ A.card + 1 :=
    (Finset.card_le_card (show verts D \ U ⊆ insert x A by intro i hi; simp [A,hi])).trans
      (Finset.card_insert_le ..)
  have := h.spare
  have := Finset.card_sdiff_add_card_eq_card hs
  unfold T at hcard
  omega

end Liu757


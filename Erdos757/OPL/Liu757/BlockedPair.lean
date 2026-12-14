module

public import OPL.Liu757.OutCharge

@[expose] public section

/-!
# Eliminating two individually unavailable arms
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Branch
variable (h : Branch O E Q Z C v x y e f g)
include h


lemma swept (ht : IsTransversal (backRows E C) T) :
    IsTransversal (backRows E C) (T \ verts C) := by
  intro i hi
  obtain ⟨j,hj⟩ := ht _ hi
  obtain ⟨hj,ht⟩ := Finset.mem_inter.mp hj
  exact ⟨j,Finset.mem_inter.mpr ⟨hj,Finset.mem_sdiff.mpr ⟨ht,
    Finset.disjoint_left.mp (mem_del.mp hi).2 hj⟩⟩⟩

lemma force_tip (ht : Minimum (backRows E C) (T \ verts C))
    (hn : ¬Can (backRows E C) {f}) (hh : (f ∩ T).Nonempty) : x ∈ T := by
  obtain ⟨j,hj⟩ := hh
  obtain ⟨hj,hT⟩ := Finset.mem_inter.mp hj
  by_cases hc : j ∈ verts C
  · exact h.rot.only_e hj hc ▸ hT
  exact (hn (can_single.mpr ⟨_,ht,⟨j,Finset.mem_inter.mpr
    ⟨hj,Finset.mem_sdiff.mpr ⟨hT,hc⟩⟩⟩⟩)).elim

lemma costly (hf : ¬Can (backRows E C) {f}) (hg : ¬Can (backRows E C) {g}) :
    τ (backRows E C) + 2 ≤ τ (crown E C f g) := by
  obtain ⟨T,ht⟩ := h.admissible.clean.opt
  have hc := h.swept (ht.1.mono ((Finset.subset_union_left :
    backRows E C ⊆ paired E C f g).trans (Finset.subset_insert ..)))
  obtain ⟨i,hi⟩ := ht.1 _ (Finset.mem_insert_self ..)
  obtain ⟨hi,hT⟩ := Finset.mem_inter.mp hi
  have hj := Finset.card_pos.mpr (show (T ∩ verts C).Nonempty from
    ⟨i,Finset.mem_inter.mpr ⟨hT,endsC_sub hi⟩⟩)
  have hu := Finset.card_sdiff_add_card_inter T (verts C)
  have hk := ht.2
  have hv := tau_le hc
  by_contra! hn
  have hm : Minimum (backRows E C) (T \ verts C) := ⟨hc,by omega⟩
  have hx := h.force_tip hm hf (ht.1 _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_insert_self ..))))
  have hy := h.swap.force_tip hm hg (ht.1 _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (by simp))))
  have hh : ({x,y}:Finset α) ⊆ T ∩ verts C :=
    Finset.insert_subset (Finset.mem_inter.mpr ⟨hx,h.rot.vc⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hy,h.rot.rot.vc⟩))
  have := Finset.card_le_card hh
  rw [Finset.card_pair h.xy] at this
  omega

lemma crown_floor (hk : τ (backRows E C) + 2 ≤ τ (crown E C f g)) :
    2 ≤ pot (insert (endsC C) O) (crown E C f g) := by
  have hh := h.pair_floor
  have hr : verts (crown E C f g) ⊆ insert v (verts (paired E C f g)) := by
    intro j hj
    obtain ⟨d,hd,hj⟩ := mem_verts.mp hj
    rcases Finset.mem_insert.mp hd with rfl|ht
    · rw [h.order] at hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl|rfl
      · exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem (subset_verts (Finset.mem_union_right _ (by simp)) h.f0.tip)
      · exact Finset.mem_insert_of_mem (subset_verts (Finset.mem_union_right _ (by simp)) h.g0.tip)
    exact Finset.mem_insert_of_mem (subset_verts ht hj)
  have hs := (Finset.card_le_card hr).trans (Finset.card_insert_le ..)
  have hu : Liu757.bill (insert (endsC C) O) (crown E C f g) =
      2 + Liu757.bill (insert (endsC C) O) (paired E C f g) := by
    rw [crown,Liu757.bill,Finset.sum_insert h.extra]
    simp [fee,h.three,Liu757.bill]
  have := h.back_bound h.cheap
  have := h.exact_pair
  unfold pot potOn at *
  omega

lemma blocked (hf : ¬Can (backRows E C) {f}) (hg : ¬Can (backRows E C) {g}) : False := by
  obtain ⟨P,hr⟩ := h.admissible.clean.reduce
  have hc := h.costly hf hg
  have ht : ArmTest O E Q Z C v x y e f g (crown E C f g) P := by
    refine ⟨h,Finset.subset_insert ..,Finset.Subset.refl _,hr,?_⟩
    intro i hi
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · by_contra hne
      have hh : total P ⊆ paired E C f g := by
        intro d hd
        exact (Finset.mem_insert.mp (hr.sub hd)).resolve_left (fun he => hne (he ▸ hd))
      have hv := h.pairclean.tau_mono hh
      rw [hr.same,h.exact_pair] at hv
      omega
    exact h.both_max (Finset.Subset.refl _) hc hr ((Finset.mem_union.mp hi).resolve_left hn)
  exact (ht.narrow (h.crown_floor hc)).2 (Finset.mem_insert_self ..)

end Branch
end Liu757

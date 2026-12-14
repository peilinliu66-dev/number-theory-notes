module

public import OPL.Liu757.SplitArm

@[expose] public section

/-!
# The exact back price on the two remaining links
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


lemma e3 : e.card = 3 := h.lin.card3 _ (Finset.mem_inter.mpr ⟨h.ee,h.eo⟩)
lemma fee_e : fee O e = 2 := by simp [fee,h.e3,h.eo]
lemma pair_bill : Liu757.bill O {f,g} = 4 := by
  simp [Liu757.bill,h.rot.ef,h.rot.fee_e,h.rot.rot.fee_e]

lemma pair_disj : Disjoint (backRows E C) {f,g} := by
  exact Finset.disjoint_right.mpr (fun i hi => by
    rcases Finset.mem_insert.mp hi with rfl|hh
    · exact h.rot.efresh
    rw [Finset.mem_singleton.mp hh]
    exact h.rot.rot.efresh)

lemma split_bill : Liu757.bill O (del E {v}) =
    Liu757.bill O (del C {v}) + Liu757.bill O (backRows E C) + 4 := by
  have hd : Disjoint (del C {v}) (backRows E C) := by
    apply Finset.disjoint_left.mpr
    intro d hd hb
    obtain ⟨i,hi⟩ := h.piece.clean _ (h.sub (del_subset _ _ hd))
    exact Finset.disjoint_left.mp (mem_del.mp hb).2 hi (subset_verts (del_subset _ _ hd) hi)
  have hs : Disjoint (del C {v}) {f,g} := by
    apply Finset.disjoint_right.mpr
    intro d hh
    rcases Finset.mem_insert.mp hh with rfl|hi
    · exact h.xf
    rw [Finset.mem_singleton.mp hi]
    exact h.swap.xf
  rw [h.hv,bill_add O (Finset.disjoint_union_left.mpr ⟨hs,h.pair_disj⟩),bill_add O hd,h.pair_bill]

lemma back_exact (h1 : τ (paired E C f g) ≤ τ (backRows E C) + 1) :
    pot O (del C {v}) + backPrice O E C = -3 := by
  have hl := h.value h1
  have hb := h.split_bill
  have hc := h.calm h.vc
  have hv := hc.cost'
  have h0 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hc.here)
  have h2 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr h.vc)
  have h3 := Finset.card_sdiff_add_card_eq_card (verts_mono h.sub)
  rw [Finset.card_singleton,←hc.full.2.1] at h0
  rw [Finset.card_singleton,←h.xsupport h.vc] at h2
  unfold pot backPrice potOn at *
  omega

lemma back_bound (h1 : τ (paired E C f g) ≤ τ (backRows E C) + 1) :
    -4 ≤ backPrice O E C := by have := h.back_exact h1;have := h.smallX;omega

lemma back_card : (backRows E C).card + C.card + 3 = E.card := by
  have hh := inc_card_add_del E (verts C)
  rw [h.port_count] at hh
  unfold backRows
  omega

lemma pair_count : (paired E C f g).card = (backRows E C).card + 2 := by
  rw [paired,Finset.card_union_of_disjoint h.pair_disj]
  simp [h.rot.ef]

lemma pair_under : paired E C f g ⊂ E := by
  have := h.pair_count
  have := h.back_card
  exact ⟨h.pair_in.trans (del_subset ..),fun hh => by have := Finset.card_le_card hh;omega⟩

lemma single_pay (hw : Can (backRows E C) {f}) :
    τ (paired E C f g) ≤ τ (backRows E C) + 1 := by
  obtain ⟨U,hu,hf⟩ := can_single.mp hw
  have hh : IsTransversal (paired E C f g) (insert y U) := by
    intro i hi
    rcases Finset.mem_union.mp hi with hd|hd
    · exact enlarge hu.1 (Finset.subset_insert ..) _ hd
    rcases Finset.mem_insert.mp hd with rfl|ht
    · exact hf.mono (Finset.inter_subset_inter (Finset.Subset.refl _) (Finset.subset_insert ..))
    rw [Finset.mem_singleton.mp ht]
    exact ⟨_,Finset.mem_inter.mpr ⟨h.g0.tip,Finset.mem_insert_self ..⟩⟩
  exact (tau_le hh).trans ((Finset.card_insert_le ..).trans_eq (by rw [hu.2]))

lemma pair_more : τ (backRows E C) < τ (paired E C f g) := not_can h.pairclean h.cannot

end Branch
end Liu757

module

public import OPL.Liu757.ArmTest

@[expose] public section

/-!
# The exterior alternatives; strict native slots and genuine positions
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace ArmTest
variable (h : ArmTest O E Q Z C v x y e f g M P)
include h


lemma link_filter :
    links (del E {v}) (native E (verts C) P) ⊆ M \ total P := by
  intro i hi
  obtain ⟨hi,hj,hk⟩ := mem_links.mp hi
  have hm : i ∉ total P := fun hh => hj
    (h.rd.toPacking.inherited (native_filter ..) hh hk)
  rw [h.hv] at hi
  rcases Finset.mem_union.mp hi with hh|hh
  · rcases Finset.mem_union.mp hh with hb|hb
    · exact (hk ((native_disj ..).symm.mono_left (subset_verts (del_subset _ _ hb)))).elim
    exact Finset.mem_sdiff.mpr ⟨h.lowerM (Finset.mem_union_left _ hb),hm⟩
  exact Finset.mem_sdiff.mpr ⟨h.lowerM (Finset.mem_union_right _ hh),hm⟩

lemma slotted (hne : (native E (verts C) P).Nonempty) :
    assignments E (native E (verts C) P) < (M \ total P).card := by
  have hp := h.rd.toPacking.mono (native_filter E (verts C) P)
  have hi : Inside (del E {v}) (native E (verts C) P) := by
    intro D hd
    have hw : D ⊆ backRows E C := (mem_native.mp hd).2
    have hv := hw.trans ((Finset.subset_union_left : backRows E C ⊆ paired E C f g).trans h.pair_in)
    exact ⟨hv,fun h' => h.rot.efresh (hw (h' (h.pair_in
      (Finset.mem_union_right _ (by simp)))))⟩
  apply lt_of_lt_of_le (hp.strict (c:=seats E) hi (h.calm h.vc).unit hne ?_)
    (Finset.card_le_card h.link_filter)
  intro D hd F hF hm hk
  exact (seats_spec (hp.piece _ hd) E).2.2 F
    (hF.trans (Finset.sdiff_subset_sdiff (del_subset ..) (Finset.Subset.refl _))) hm hk

lemma scarce : assignments E (native E (verts C) P) ≤ (M \ total P).card ∧
    ((M \ total P).card = 1 → assignments E (native E (verts C) P) = 0) := by
  rcases (native E (verts C) P).eq_empty_or_nonempty with he|hn
  · simp [assignments,he]
  have hh := h.slotted hn
  omega

lemma outer_cost :
    (pos (E \ total P) (verts (total P) \ verts C)).card ≤ 2 + 3 * (M \ total P).card := by
  let I := verts (total P) \ verts C
  have hs : pos (E \ total P) I ⊆ pos {e} I ∪ pos (M \ total P) I := by
    intro p hp
    obtain ⟨hh,hi,hj⟩ := mem_pos.mp hp
    obtain ⟨he,hne⟩ := Finset.mem_sdiff.mp hh
    rw [h.ev] at he
    rcases Finset.mem_union.mp he with h0|h0
    · rcases Finset.mem_union.mp h0 with h1|h1
      · exact ((Finset.mem_sdiff.mp hi).2 (subset_verts h1 hj)).elim
      exact Finset.mem_union_right _ (mem_pos.mpr
        ⟨Finset.mem_sdiff.mpr ⟨h.lowerM (Finset.mem_union_left _ h1),hne⟩,hi,hj⟩)
    rcases Finset.mem_insert.mp h0 with h1|h1
    · exact Finset.mem_union_left _ (mem_pos.mpr ⟨Finset.mem_singleton.mpr h1,hi,hj⟩)
    exact Finset.mem_union_right _ (mem_pos.mpr
      ⟨Finset.mem_sdiff.mpr ⟨h.lowerM (Finset.mem_union_right _ h1),hne⟩,hi,hj⟩)
  have hu : (pos {e} I).card ≤ 2 := by
    rw [pos_left,Finset.sum_singleton]
    have hi : e ∩ I ⊆ e \ verts C := fun i hh =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hh).1,
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hh).2).2⟩
    have hh := Finset.card_sdiff_add_card_inter e (verts C)
    rw [h.e3,h.ec,Finset.card_singleton] at hh
    exact (Finset.card_le_card hi).trans (by omega)
  have ha := (h.admissible.mono (Finset.sdiff_subset.trans h.upperM : M \ total P ⊆ _)).pos_bound I
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hu ha))

lemma price (hk : (foreign E (verts C) P).card ≤ k) :
    6 * pot (insert (endsC C) O) M + 3 * ((M \ total P).card : ℤ) +
      (if (M \ total P).card = 1 then 3 else 0) ≤ 6 * k + 4 := by
  have hu := Finset.sum_le_sum (s:=foreign E (verts C) P) (fun _ hd => h.forced hd)
  have hv := Finset.sum_le_sum (s:=native E (verts C) P) (fun _ hd =>
    h.nativeRate (mem_native.mp hd).2 (h.rd.piece _ (mem_native.mp hd).1))
  have hh : (∑ D ∈ native E (verts C) P, margin O E C D) +
      (∑ D ∈ foreign E (verts C) P, margin O E C D) = ∑ D ∈ P, margin O E C D :=
    Finset.sum_filter_add_sum_filter_not ..
  rw [Finset.sum_const,nsmul_eq_mul] at hu
  rw [←Finset.mul_sum,←Nat.cast_sum] at hv
  change _ ≤ 3 * (assignments E (native E (verts C) P) : ℤ) at hv
  have ht := (add_le_add hv hu)
  rw [hh] at ht
  simp only [margin,Finset.sum_sub_distrib,←Finset.mul_sum,←Nat.cast_sum,←h.rd.toPacking.pot] at ht
  have hr := pot_reduction (insert (endsC C) O) h.rd.sub h.rd.same
  have hb := bill_lower (insert (endsC C) O) (M \ total P)
  have ho := (h.rd.toPacking.outerLe E C).trans h.outer_cost
  have := h.scarce
  split <;> omega

end ArmTest
end Liu757

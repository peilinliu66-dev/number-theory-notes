module

public import OPL.Liu757.AmendLedger

@[expose] public section

/-!
# Foreign and native pieces
Only contacts whose original edge can actually meet a native piece
need be counted: the fresh replacement absorbs its own positions.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


def off (E : Family α) (U : Finset α) (P : Collection α) : Family α :=
  Inc (Inc E U) (verts (total (native E U P)))

lemma mem_off : e ∈ off E U P ↔
    e ∈ Inc E U ∧ ¬Disjoint e (verts (total (native E U P))) := mem_inc

lemma native_filter (E : Family α) (U : Finset α) (P : Collection α) :
    native E U P ⊆ P := Finset.filter_subset .. 

lemma foreign_filter (E : Family α) (U : Finset α) (P : Collection α) :
    foreign E U P ⊆ P := Finset.filter_subset ..

lemma native_disj (E : Family α) (U : Finset α) (P : Collection α) :
    Disjoint (verts (total (native E U P))) U :=
  (verts_del_disjoint E U).mono_left (verts_mono (native_sub ..))

lemma Packing.new_disj (h : Packing P) (E : Family α) (U : Finset α) :
    Disjoint (verts (total (native E U P))) (verts (newRows E U P)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨e,he,hxe⟩ := mem_verts.mp hy
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
  exact hn (native_sub E U P (h.inherited (native_filter ..) he
    (Finset.not_disjoint_iff.mpr ⟨x,hxe,hx⟩)))

lemma off_buried (hc : Clean E) (U : Finset α) (P : Collection α) :
    (off E U P).card + (buried E U).card ≤ (Inc E U).card := by
  have hs : off E U P ⊆ Inc E U \ buried E U := by
    intro e he
    obtain ⟨he,hn⟩ := mem_off.mp he
    exact Finset.mem_sdiff.mpr ⟨he,fun hb => hn
      ((native_disj E U P).symm.mono_left (mem_buried.mp hb).2)⟩
  exact (Nat.add_le_add_right (Finset.card_le_card hs) _).trans_eq
    (Finset.card_sdiff_add_card_eq_card (buried_inc hc _))

lemma Packing.off_links (h : Packing P) (E : Family α) (U : Finset α) :
    (links E (native E U P)).card ≤ (off E U P).card + (missingRows E U P).card := by
  have hs : links E (native E U P) ⊆ off E U P ∪ missingRows E U P := by
    intro e he
    obtain ⟨he,hm,ht⟩ := mem_links.mp he
    by_cases hd : Disjoint e U
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨mem_del.mpr ⟨he,hd⟩,
        fun hp => hm (h.inherited (native_filter ..) hp ht)⟩)
    · exact Finset.mem_union_left _ (mem_off.mpr ⟨mem_inc.mpr ⟨he,hd⟩,ht⟩)
  exact (Finset.card_le_card hs).trans (Finset.card_union_le ..)

lemma Amend.abroad (ha : Amend O E Q M U) (h : Challenge O E) (hr : Reduces M P) :
    ∑ B ∈ foreign E U P, residual E Q U B ≤ 4 * ((foreign E U P).card : ℤ) := by
  have hk := Finset.sum_le_sum (s := foreign E U P) (fun B hb =>
    ha.bound h ((sub_total (mem_foreign.mp hb).1).trans hr.sub) (hr.piece _ (mem_foreign.mp hb).1))
  simpa [mul_comm] using hk

lemma Amend.home (ha : Amend O E Q M U) (h : Challenge O E) (hr : Reduces M P)
    (hs : del E U ⊂ E) (hn : (native E U P).Nonempty) :
    (∑ B ∈ native E U P, residual E Q U B) + (native E U P).card + 1 ≤
      ((off E U P).card : ℤ) + (missingRows E U P).card := by
  have hp := hr.toPacking.mono (native_filter E U P)
  have hc := hp.norm_charge (native_inside hs P) h.piece
    (fun B hb => ha.good h ((sub_total (mem_native.mp hb).1).trans hr.sub) (hp.piece _ hb)) hn
  have hl := hr.toPacking.off_links E U
  rw [hp.residual_native (native_sub ..)]
  omega

lemma Amend.home_one (ha : Amend O E Q M U) (h : Challenge O E) (hr : Reduces M P)
    (hs : del E U ⊂ E) (hb : B ∈ native E U P) :
    residual E Q U B ≤ 2 := by
  have hp := hr.piece _ (mem_native.mp hb).1
  have hg := ha.good h ((sub_total (mem_native.mp hb).1).trans hr.sub) hp
  have hc := hg.norm_one (native_inside hs P B hb) h.piece hp
  have hd := (verts_del_disjoint E U).mono_left (verts_mono (mem_native.mp hb).2)
  rw [residual,Finset.sdiff_eq_self_of_disjoint hd]
  omega

lemma Amend.home_tight (ha : Amend O E Q M U) (h : Challenge O E) (hr : Reduces M P)
    (hs : del E U ⊂ E) (hb : B ∈ native E U P) (hk : residual E Q U B = 2) :
    excess Q B = 2 ∧ idle Q E B = 0 ∧ 3 ≤ (ports E B).card := by
  have hp := hr.piece _ (mem_native.mp hb).1
  have hg := ha.good h ((sub_total (mem_native.mp hb).1).trans hr.sub) hp
  have hd := (verts_del_disjoint E U).mono_left (verts_mono (mem_native.mp hb).2)
  rw [residual,Finset.sdiff_eq_self_of_disjoint hd] at hk
  exact hg.norm_one_eq (native_inside hs P B hb) h.piece hp (by omega)

lemma Amend.home_flock (ha : Amend O E Q M (verts A)) (h : Challenge O E)
    (hr : Reduces M P) (hf : Flock O E A) (hn : A.Nonempty) :
    (∑ B ∈ native E (verts A) P, residual E Q (verts A) B) + 4 * A.card + 2 ≤
      ((Inc E (verts A)).card : ℤ) + (missingRows E (verts A) P).card := by
  rcases (native E (verts A) P).eq_empty_or_nonempty with he|hh
  · have hk := hf.ge h.admiss hn
    rw [he,Finset.sum_empty]
    omega
  have hk := ha.home h hr (pin_delete hf.sub (hf.ne hn)) hh
  have hh' := Finset.card_pos.mpr hh
  have hl := off_buried h.piece.clean (verts A) P
  have hm := hf.buried h.piece.clean
  omega

/-- A quick exclusion rule, prior to any more refined structural
analysis of the special pieces. -/
lemma Amend.quick (ha : Amend O E Q M (verts A)) (h : Challenge O E)
    (hr : Reduces M P) (hf : Flock O E A) (hn : A.Nonempty)
    (hw : (verts M).card + (verts A).card ≤ (verts E).card + k) :
    excess O E + 18 * ((τ M : ℤ) - τ (del E (verts A))) +
      bonus O (Inc E (verts A)) + 2 ≤
      4 * ((foreign E (verts A) P).card : ℤ) + 4 * A.card + 4 * k +
        toll Q (newRows E (verts A) P) (verts A) := by
  have hl := ha.flock hr hf h.admiss hw
  rw [←partition] at hl
  have hb := ha.abroad h hr
  have hm := ha.home_flock h hr hf hn
  omega

end Liu757

module

public import OPL.Liu757.CrownBorder

@[expose] public section

/-!
# Charging only genuine external positions of special pieces
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


def outer (E C D : Family α) := pos (E \ D) (verts D \ verts C)

noncomputable def margin (O E C D : Family α) : ℤ :=
  6 * pot (insert (endsC C) O) D - 2 * (outer E C D).card

lemma Packing.outerLe (hp : Packing P) (E C : Family α) :
    ∑ D ∈ P, (outer E C D).card ≤ (pos (E \ total P) (verts (total P) \ verts C)).card := by
  have hd : (P : Set (Family α)).PairwiseDisjoint (fun D => verts D \ verts C) := by
    intro D hd F hf hn
    exact (hp.disj hd hf hn).mono Finset.sdiff_subset Finset.sdiff_subset
  refine le_trans ?_ (pos_sum_le hd (E \ total P) (V:=verts (total P) \ verts C) ?_) 
  · apply Finset.sum_le_sum
    intro D hD
    apply Finset.card_le_card
    intro p hq
    obtain ⟨ha,hb,hc⟩ := mem_pos.mp hq
    have hh : p ∈ ports E D := mem_pos.mpr ⟨ha,Finset.sdiff_subset hb,hc⟩
    rw [hp.ports_eq hD] at hh
    exact mem_pos.mpr ⟨(mem_pos.mp hh).1,hb,hc⟩
  intro D hd i hi
  exact Finset.mem_sdiff.mpr ⟨verts_mono (sub_total hd) (Finset.sdiff_subset hi),(Finset.mem_sdiff.mp hi).2⟩

lemma bill_unseen (O E : Family α) (hh : U ∉ E) : bill (insert U O) E = bill O E := by
  apply Finset.sum_congr rfl
  intro d hd
  have hn : d ≠ U := by rintro rfl;contradiction
  simp [fee,hn]

namespace Branch
variable (h : Branch O E Q Z C v x y e f g)
include h


lemma compact_pay (hs : D ⊆ crown E C f g) :
    3 * L (insert (endsC C) O) D ≤ 2 * (outer E C D).card := by
  let J := insert (endsC C) O
  have hh : ∀ I ∈ layout J D, credit D I + 1 ≤ (pos (E \ D) I).card := by
    intro I hi
    have hc := chosen_scored hi
    have he := h.sharp.strict (h.aligned hs hc.1).1
    have hp := pos_diff (Finset.inter_subset_left : E ∩ D ⊆ E) I
    have hq := Finset.card_le_card (pos_mono
      (Finset.inter_subset_right : E ∩ D ⊆ D) (Finset.Subset.refl I))
    have heq : E \ (E ∩ D) = E \ D := by ext;simp
    rw [heq] at hp
    have := hc.2
    unfold credit at *
    omega
  have hc := Finset.sum_le_sum hh
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at hc
  have hv : ∀ I ∈ layout J D, I ⊆ verts D \ verts C := by
    intro I hi i hii
    have hs' := (chosen_scored hi).1
    exact Finset.mem_sdiff.mpr ⟨hs'.sub hii,
      Finset.disjoint_left.mp (h.aligned hs hs').2 hii⟩
  have hk := hc.trans (pos_sum_le (chosen J D).1.disj (E \ D) hv)
  have hx := Finset.sum_le_sum (s:=layout J D)
    (fun _ hi => (chosen_scored hi).1.max_credit)
  rw [Finset.sum_const,smul_eq_mul] at hx
  change L J D + (layout J D).card ≤ (outer E C D).card at hk
  change L J D ≤ (layout J D).card * 2 at hx
  change 3 * L J D ≤ 2 * (outer E C D).card
  omega

lemma crownSmall : measure (crown E C f g) < measure E := by
  have hl : verts (crown E C f g) ⊆ verts E := by
    intro i hi
    obtain ⟨d,hd,hi⟩ := mem_verts.mp hi
    rcases Finset.mem_insert.mp hd with rfl|hh
    · exact verts_mono h.sub (endsC_sub hi)
    exact subset_verts (h.pair_under.1 hh) hi
  have := Finset.card_le_card hl
  have := h.back_card;have := h.pair_count
  have hk := Finset.card_insert_le (endsC C) (paired E C f g)
  have := h.size; have := h.exact
  change (crown E C f g).card ≤ (paired E C f g).card + 1 at hk
  unfold measure
  omega

lemma foreignRate (hs : D ⊆ crown E C f g) (hd : Piece D)
    (hn : ¬ PairCompatible D) : margin O E C D ≤ 6 := by
  have hm : measure D < measure E := lt_of_le_of_lt
    (Nat.add_le_add (Finset.card_le_card (verts_mono hs)) (Finset.card_le_card hs)) h.crownSmall
  have hg := h.ih _ _ hm (h.admissible.mono hs) hd
  have ht : excess (insert (endsC C) O) D ≤ 2 := Or.resolve_right hg.bound (fun hh => hn hh.2.2)
  have hh := h.compact_pay hs
  unfold margin excess at *
  omega

lemma nativeRate (hs : D ⊆ backRows E C) (hd : Piece D) :
    margin O E C D ≤ 3 * seats E D := by
  have hu := hs.trans (Finset.subset_union_left : backRows E C ⊆ paired E C f g)
  have hw := Finset.ssubset_of_subset_of_ssubset hu h.pair_under
  have hg := h.ih O _ (measure_lt hw) ((h.guarded _ h.vc).mono (hu.trans h.pair_in)) hd
  have hh := h.sharp.thirds hw hd hg
  have ha := (verts_del_disjoint E (verts C)).mono_left (verts_mono hs)
  unfold margin outer
  rw [Finset.sdiff_eq_self_of_disjoint ha]
  unfold pot potOn at hh ⊢
  rw [bill_unseen O D (fun ht => h.extra (hu ht))]
  unfold ports at hh
  omega

end Branch
end Liu757

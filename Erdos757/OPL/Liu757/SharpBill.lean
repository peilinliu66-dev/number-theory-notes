module

public import OPL.Liu757.Thirds

@[expose] public section

/-!
# An exact sharp bill, including arbitrary deletions and isolated vertices
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


def penalty (O : Family α) (e : Finset α) : ℤ := 6 * (fee O e : ℤ) - 6 - 2 * e.card

def loss (O E : Family α) : ℤ := ∑ e ∈ E, penalty O e

lemma loss_cost (O E : Family α) (hv : verts E ⊆ U) :
    loss O E = 6 * (bill O E : ℤ) - 6 * E.card - 2 * (pos E U).card := by
  have he : (pos E U).card = ∑ e ∈ E, e.card := by
    rw [pos_left]
    exact Finset.sum_congr rfl (fun _ he =>
      congrArg Finset.card (Finset.inter_eq_left.mpr ((subset_verts he).trans hv)))
  simp only [loss,penalty,bill,he,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    ←Finset.mul_sum,Nat.cast_sum,mul_comm ((E.card : ℤ))]

lemma penalty_size (O : Family α) (he : e.card ≤ 3) : 0 ≤ penalty O e := by
  have := (fee_range O e).1
  unfold penalty
  omega

lemma penalty_bad (O : Family α) (he : e.card ≤ 3) (ho : e ∉ O) :
    6 ≤ penalty O e := by
  have h : 3 ≤ fee O e := by unfold fee;split_ifs <;> first | decide | contradiction
  unfold penalty
  omega

lemma loss_zero (h : ∀ e ∈ E, e.card ≤ 3) (O : Family α) : 0 ≤ loss O E :=
  Finset.sum_nonneg fun e he => penalty_size O (h e he)

lemma loss_min (h : ∀ e ∈ E, e.card ≤ 3) (he : e ∈ E) (O : Family α) :
    penalty O e ≤ loss O E := by
  have hh : ∑ g ∈ ({e} : Family α), penalty O g ≤ loss O E :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr he)
      (fun g hg _ => penalty_size O (h _ hg))
  simpa using hh

lemma loss_ordinary (h : ∀ e ∈ E, e.card ≤ 3) (hl : loss O E < 6) : E ⊆ O := by
  intro e he
  by_contra hn
  exact hl.not_ge ((penalty_bad _ (h _ he) hn).trans (loss_min h he O))

noncomputable def assignments (E : Family α) (P : Collection α) : ℕ :=
  ∑ B ∈ P, seats E B

lemma Sharp.total_price (h : Sharp O E) (hp : Packing P) (hi : Inside E P)
    (hg : ∀ B ∈ P, Good O B) :
    6 * pot O (total P) ≤ 2 * ((ports E (total P)).card : ℤ) + 3 * assignments E P := by
  have hs := Finset.sum_le_sum (s:=P) (fun B hb => h.thirds (hi B hb) (hp.piece B hb)
    (hg B hb))
  rw [hp.pot]
  unfold assignments ports
  rw [←hp.total_ports]
  simpa only [Finset.sum_add_distrib,←Finset.mul_sum,Nat.cast_sum] using hs

lemma Sharp.strict_rows (h : Sharp O E) (hp : Packing P) (hi : Inside E P)
    (hn : (E \ total P).Nonempty) :
    assignments E P < (E \ total P).card := by
  rcases P.eq_empty_or_nonempty with rfl|hne
  · simpa [assignments] using Finset.card_pos.mpr hn
  exact (hp.strict (c:=seats E) hi h.piece hne
    (fun _ hb => (seats_spec (hp.piece _ hb) E).2.2)).trans_le
      (Finset.card_le_card (Finset.filter_subset ..))

lemma ports_price (hs : F ⊆ E) (hv : Disjoint U (verts F)) :
    (ports E F).card + (pos E U).card ≤ (pos (E \ F) (verts E)).card := by
  have hh := pos_diff hs U
  rw [pos_zero hv.symm] at hh
  rw [←show (pos (E \ F) U).card = (pos E U).card by omega, ports,
    ←pos_add _ hv.symm]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hp,_,hm⟩ := mem_pos.mp hp
  exact mem_pos.mpr ⟨hp,subset_verts (Finset.mem_sdiff.mp hp).1 hm,hm⟩

lemma Sharp.price (h : Sharp O E) (hp : Packing P) (hi : Inside E P)
    (hg : ∀ B ∈ P, Good O B) (hn : (E \ total P).Nonempty)
    (hv : Disjoint U (verts (total P))) :
    6 * pot O E + 3 * ((E \ total P).card : ℤ) + loss O (E \ total P) +
       12 * (verts E \ verts (total P)).card + 2 * (pos E U).card + 3 ≤
        54 * ((τ E : ℤ) - τ (total P)) := by
  have ht := h.total_price hp hi hg
  have hx := h.strict_rows hp hi hn
  have hh := pot_sub O hi.sub
  have hk := ports_price hi.sub hv
  rw [loss_cost _ _ (verts_mono (Finset.sdiff_subset : E \ total P ⊆ E))]
  omega

end Liu757

module

public import OPL.Liu757.Balance

@[expose] public section

/-!
# Exact normal form of the replacement ledger
The premium is zero at ordinary triples, two at marked triples,
five at pairs and eight at singletons. Unlike a bound of three
on the number of contacts, this distinguishes short edges exactly.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


def prem (O : Family α) (e : Finset α) : ℕ := 2 * fee O e - e.card - 1

def bonus (O E : Family α) : ℕ := ∑ e ∈ E, prem O e

def mass (O E : Family α) (V : Finset α) : ℤ := 2 * (bill O E : ℤ) - (pos E V).card

lemma bonus_mono (O : Family α) (h : F ⊆ E) : bonus O F ≤ bonus O E :=
  Finset.sum_le_sum_of_subset h

lemma bonus_add (O : Family α) (h : Disjoint F G) :
    bonus O (F ∪ G) = bonus O F + bonus O G := Finset.sum_union h

lemma mass_add (O : Family α) (V : Finset α) (h : Disjoint F G) :
    mass O (F ∪ G) V = mass O F V + mass O G V := by
  unfold mass
  rw [bill_add _ h,pos_add_edges _ h]
  omega

lemma mass_erase (O : Family α) (he : e ∈ E) (V : Finset α) :
    mass O E V = mass O {e} V + mass O (E.erase e) V := by
  rw [←mass_add O V (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase e E))]
  simp [he]

lemma mass_single (O : Family α) (V e : Finset α) :
    mass O {e} V = 2 * (fee O e : ℤ) - (e ∩ V).card := by
  simp [mass,bill,pos_left]

lemma mass_diff (O : Family α) (V : Finset α) (h : F ⊆ E) :
    mass O (E \ F) V + mass O F V = mass O E V := by
  rw [←mass_add O V Finset.sdiff_disjoint,Finset.sdiff_union_of_subset h]

lemma bill_agree (h : ∀ e ∈ F, e ∈ Q ↔ e ∈ O) : bill Q F = bill O F := by
  apply Finset.sum_congr rfl
  intro e he
  simp only [fee,h e he]

lemma mass_agree (h : ∀ e ∈ F, e ∈ Q ↔ e ∈ O) (V : Finset α) : mass Q F V = mass O F V :=
  by rw [mass,mass,bill_agree h]

lemma norm_agree (h : ∀ e ∈ F, e ∈ Q ↔ e ∈ O) (E : Family α) (V : Finset α) :
    norm E Q F V = norm E O F V := by
  unfold norm pot potOn
  rw [bill_agree h]

lemma Admiss.mass_bound (h : Admiss O E) (hd : Disjoint U V) :
    (E.card : ℤ) + (pos E U).card + bonus O E ≤ mass O E V := by
  have hf : ∀ e ∈ E, 1 + (e ∩ U).card + prem O e + (e ∩ V).card ≤ 2 * fee O e := by
    intro e he
    have hk := Finset.card_le_card (Finset.inter_subset_left (s₁ := e) (s₂ := U ∪ V))
    rw [Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint (hd.mono Finset.inter_subset_right Finset.inter_subset_right)] at hk
    have hc := h.size e he
    have hm := (fee_range O e).1
    unfold prem
    omega
  have hl := Finset.sum_le_sum hf
  simp only [Finset.sum_add_distrib, Finset.sum_const,Nat.smul_one_eq_cast,Nat.cast_id,
    ←Finset.mul_sum,←pos_left] at hl
  unfold mass bill bonus
  omega

lemma Admiss.removed (h : Admiss O E) (hs : F ⊆ del E U) (hd : Disjoint U V) :
    ((Inc E U).card : ℤ) + (del E U \ F).card + (pos E U).card + bonus O (Inc E U) ≤
      mass O E V - mass O F V := by
  have hf := hs.trans (del_subset ..)
  have hb := (h.mono (show E \ F ⊆ E from Finset.sdiff_subset)).mass_bound hd
  have hx : Inc E U ⊆ E \ F := by
    rw [←inc_del]
    exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hs
  have hp := Finset.card_le_card (pos_mono hx (Finset.Subset.refl U))
  rw [pos_inc] at hp
  have hl := bonus_mono O hx
  have he := Finset.card_sdiff_add_card_eq_card hf
  have he' := Finset.card_sdiff_add_card_eq_card hs
  have he'' := Finset.card_sdiff_add_card_eq_card (del_subset E U)
  rw [inc_del] at he''
  have hm := mass_diff O V hf
  omega

lemma Admiss.norm_bound (h : Admiss O E) (hs : F ⊆ del E U)
    (hv : Disjoint U V) (hN : Disjoint F N) (ha : ∀ e ∈ F, e ∈ Q ↔ e ∈ O)
    (hw : (verts (F ∪ N)).card + U.card ≤ (verts E).card + k) :
    2 * pot O E + 18 * ((τ (F ∪ N) : ℤ) - τ E) + 4 * (U.card : ℤ) +
      (Inc E U).card + (del E U \ F).card + (pos E U).card + bonus O (Inc E U) ≤
      norm E Q (F ∪ N) V + 4 * (k : ℤ) + mass Q N V := by
  have hb := h.removed hs hv
  have hm := mass_add Q V hN
  rw [mass_agree ha V] at hm
  unfold norm pot potOn
  unfold mass at *
  omega

end Liu757

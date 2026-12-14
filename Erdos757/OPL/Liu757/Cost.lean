module

public import OPL.Liu757.Cuts

@[expose] public section

/-!
# The labelled auxiliary problem: edge costs and potential
Following §§2–6 of Peilin Liu.  O is the set of ordinary labels;
the ordinary subfamily of E is E ∩ O.  Thus a deletion or a reduction
does not expose a previously marked edge. Ground sets bigger than
the support are accounted for by potOn, in particular after deletions.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E B F G : Family α} {V : Finset α}
  {P : Collection α} {e : Finset α}

structure Admiss (O E : Family α) : Prop where
  clean : Clean E
  size : ∀ e ∈ E, e.card ≤ 3
  ordinary : InQ (E ∩ O)

theorem InQ.admiss (h : InQ E) : Admiss E E :=
  ⟨h.clean, fun e he => (h.l3.card3 e he).le, by simpa⟩

theorem Admiss.mono (h : Admiss O E) (hf : F ⊆ E) : Admiss O F :=
  ⟨h.clean.mono hf, fun e he => h.size e (hf he),
   h.ordinary.mono (Finset.inter_subset_inter hf (Finset.Subset.refl _))⟩

/-- A change of labels must explicitly be justified. -/
theorem Admiss.restrict (h : Admiss O E) (hf : E ∩ F ⊆ E ∩ O) : Admiss F E :=
  ⟨h.clean,h.size,h.ordinary.mono hf⟩

def fee (O : Family α) (e : Finset α) : ℕ :=
  if e.card = 1 then 5 else if e.card = 2 then 4 else if e ∈ O then 2 else 3

def bill (O E : Family α) : ℕ := ∑ e ∈ E, fee O e

noncomputable def potOn (O E : Family α) (V : Finset α) : ℤ :=
  9 * (τ E : ℤ) - 2 * V.card - bill O E

noncomputable def pot (O E : Family α) : ℤ := potOn O E (verts E)

theorem fee_range (O : Family α) (e : Finset α) : 2 ≤ fee O e ∧ fee O e ≤ 5 := by
  unfold fee
  split_ifs <;> decide

theorem Admiss.ordinary_fee (h : Admiss O E) (he : e ∈ E) (ho : e ∈ O) : fee O e = 2 := by
  have hc := h.ordinary.l3.card3 e (Finset.mem_inter.mpr ⟨he,ho⟩)
  simp [fee,hc,ho]

theorem fee_pair (O : Family α) (he : e.card = 2) : fee O e = 4 := by simp [fee,he]
theorem fee_singleton (O : Family α) (he : e.card = 1) : fee O e = 5 := by simp [fee,he]
theorem fee_mark (he : e.card = 3) (ho : e ∉ O) : fee O e = 3 := by simp [fee,he,ho]

theorem bill_lower (O E : Family α) : 2 * E.card ≤ bill O E := by
  have hs := Finset.sum_le_sum (s := E) (fun e _ => (fee_range O e).1)
  rw [Finset.sum_const_nat (m := 2) (fun _ _ => rfl),Nat.mul_comm] at hs
  exact hs

theorem bill_diff (O : Family α) (hf : F ⊆ E) : bill O (E \ F) + bill O F = bill O E :=
  Finset.sum_sdiff hf

theorem bill_add (O : Family α) (hd : Disjoint E F) :
    bill O (E ∪ F) = bill O E + bill O F := Finset.sum_union hd

theorem Admiss.bill_ordinary (h : Admiss O E) (hf : F ⊆ E ∩ O) :
    bill O F = 2 * F.card := by
  rw [bill, Nat.mul_comm]
  exact Finset.sum_const_nat (fun e he => h.ordinary_fee (Finset.mem_inter.mp (hf he)).1
    (Finset.mem_inter.mp (hf he)).2)

theorem InQ.bill (h : InQ E) : Liu757.bill E E = 2 * E.card :=
  h.admiss.bill_ordinary (by simp)

theorem InQ.ptwo (h : InQ E) : PTwo E ↔ pot E E ≤ 2 := by
  unfold PTwo pot potOn
  rw [h.bill]
  omega

theorem pot_ground (O : Family α) (hv : verts E ⊆ V) :
    pot O E = potOn O E V + 2 * (V \ verts E).card := by
  have hk := Finset.card_sdiff_add_card_eq_card hv
  unfold pot potOn
  omega

theorem pot_reduction (O : Family α) (hf : F ⊆ E) (ht : τ F = τ E) :
    pot O F = pot O E + bill O (E \ F) + 2 * (verts E \ verts F).card := by
  have hn := Finset.card_sdiff_add_card_eq_card (verts_mono hf)
  have hb := bill_diff O hf
  unfold pot potOn
  omega

theorem Packing.bill (h : Packing P) (O : Family α) :
    Liu757.bill O (total P) = ∑ B ∈ P, Liu757.bill O B := by
  exact Finset.sum_biUnion (fun _ hb _ hc hbc => h.edges hb hc hbc)

theorem Packing.pot (h : Packing P) (O : Family α) :
    Liu757.pot O (total P) = ∑ B ∈ P, Liu757.pot O B := by
  unfold Liu757.pot potOn
  rw [h.t,h.n,h.bill]
  simp only [Nat.cast_sum,Finset.mul_sum,Finset.sum_sub_distrib]

theorem Reduces.pot (h : Reduces E P) (O : Family α) :
    (∑ B ∈ P, Liu757.pot O B) =
    Liu757.pot O E + bill O (E \ total P) + 2 * (verts E \ verts (total P)).card := by
  rw [← h.toPacking.pot O]
  exact pot_reduction O h.sub h.same

theorem pot_sub (O : Family α) (h : F ⊆ E) :
    pot O F = pot O E + 9 * ((τ F : ℤ) - τ E) +
    bill O (E \ F) + 2 * (verts E \ verts F).card := by
  have hn := Finset.card_sdiff_add_card_eq_card (verts_mono h)
  have hb := bill_diff O h
  unfold pot potOn
  omega

/-- The singleton-edge branch is isolated before every degree count. -/
theorem Piece.singleton_fee (h : Piece E) (he : e ∈ E) (hs : e.card = 1) (O : Family α) :
    E = {e} ∧ pot O E = 2 ∧ PairCompatible E := by
  have hm : E.card ≤ 1 := by
    by_contra! hlt
    have := h.size_two he hlt
    omega
  have heq : E = {e} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨he,fun x hx => Finset.card_le_one.mp hm _ hx _ he⟩
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hs
  subst E
  have ht := h.crit.save h.clean he
  simp at ht
  have hpot : pot O {{x}} = 2 := by
    simp [pot,potOn,bill,fee,verts,← ht]
  refine ⟨rfl,hpot,?_⟩
  intro u hu v hv
  simp [verts] at hu hv
  subst u; subst v
  obtain ⟨T,hT,hx⟩ := h.crit.available h.clean (show x ∈ verts {{x}} by simp [verts])
  exact ⟨T,hT,hx,hx⟩

end Liu757

module

public import OPL.Liu757.Links

@[expose] public section

/-!
# Strict matching for subpieces
Peilin Liu, *Five ninths*, Lemma 3 (after Davis).
Slots are actual elements of 'Family α × ℕ', so the matching controls
the number of distinct links, not just the number of distinct contact
vertices. No marked/ordinary or uniformity assumption is needed here.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {E B F : Family α}
  {P R : Collection α} {e : Finset α} {c : Family α → ℕ}

def slots (P : Collection α) (c : Family α → ℕ) : Finset (Family α × ℕ) :=
  P.biUnion (fun B => (Finset.range (c B)).image (Prod.mk B))

lemma mem_slots {z : Family α × ℕ} : z ∈ slots P c ↔ z.1 ∈ P ∧ z.2 < c z.1 := by
  rcases z with ⟨B,i⟩
  simp [slots]

lemma card_slots (P : Collection α) (c : Family α → ℕ) :
    (slots P c).card = ∑ B ∈ P, c B := by
  unfold slots
  have hd : (P : Set (Family α)).PairwiseDisjoint
      (fun B => (Finset.range (c B)).image (Prod.mk B)) := by
    intro B _ F _ hn
    apply Finset.disjoint_left.mpr
    rintro z hz hz'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hz'
    exact hn (congrArg Prod.fst eq.symm)
  rw [Finset.card_biUnion hd]
  apply Finset.sum_congr rfl
  intro B _
  rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),Finset.card_range]

def choices (P : Collection α) (c : Family α → ℕ) (e : Finset α) :=
  (slots P c).filter (fun z => ¬ Disjoint e (verts z.1))

def Allocated (L : Family α) (P : Collection α) (c : Family α → ℕ) : Prop :=
  ∃ f : ↥L → Family α × ℕ, Function.Injective f ∧
    ∀ e : ↥L, f e ∈ choices P c e.val

lemma debit_hall {L : Family α} (h : Packing P) (hL : L ⊆ links E P)
    (hmiss : (links E P).card ≤ L.card + 1) (hb : L.card ≤ ∑ B ∈ P, c B)
    (hprev : ∀ R ⊂ P, R.Nonempty → (∑ B ∈ R, c B) < (links E R).card) :
    Allocated L P c := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun e : ↥L => choices P c e.val)).mp
  intro S
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp
  let R := P.filter (fun B => ∀ e ∈ S, Disjoint e.val (verts B))
  have hr : R ⊆ P := Finset.filter_subset _ _
  have hss : R ⊂ P := by
    obtain ⟨e,he⟩ := hne
    obtain ⟨B,hB,hc⟩ := touches.mp (mem_links.mp (hL e.property)).2.2
    exact (Finset.ssubset_iff_of_subset hr).mpr ⟨B,hB,
      fun hh => hc ((Finset.mem_filter.mp hh).2 e he)⟩
  have hslots : slots (P \ R) c ⊆ S.biUnion (fun e => choices P c e.val) := by
    intro z hz
    obtain ⟨hB,hi⟩ := mem_slots.mp hz
    obtain ⟨hzP,hzR⟩ := Finset.mem_sdiff.mp hB
    have ht : ¬ ∀ e ∈ S, Disjoint e.val (verts z.1) :=
      fun hf => hzR (Finset.mem_filter.mpr ⟨hzP,hf⟩)
    push Not at ht
    obtain ⟨e,he,hc⟩ := ht
    exact Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_filter.mpr
      ⟨mem_slots.mpr ⟨hzP,hi⟩,hc⟩⟩
  have hdis : Disjoint (links E R) (S.image Subtype.val) := by
    apply Finset.disjoint_left.mpr
    intro e he hs
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨B,hB,hn⟩ := touches.mp (mem_links.mp he).2.2
    exact hn ((Finset.mem_filter.mp hB).2 x hx)
  have hsub : links E R ∪ S.image Subtype.val ⊆ links E P :=
    Finset.union_subset (h.links_mono hr) (by
      intro e he
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
      exact hL x.property)
  have hl := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,Finset.card_image_of_injective _
    Subtype.val_injective] at hl
  have he : S.card + (∑ B ∈ R, c B) ≤ L.card := by
    rcases R.eq_empty_or_nonempty with h0 | hn
    · have hi := Finset.card_le_card (show S.image Subtype.val ⊆ L from by
        intro e hv
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
        exact x.property)
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at hi
      simpa [h0] using hi
    · have ht := hprev _ hss hn
      apply Nat.le_of_succ_le_succ
      rw [← Nat.add_succ, Nat.add_comm]
      exact (Nat.add_le_add_right (Nat.succ_le_of_lt ht) _).trans (hl.trans hmiss)
  have hsum := Finset.sum_sdiff (f := c) hr
  apply le_trans _ (Finset.card_le_card hslots)
  rw [card_slots]
  exact Nat.le_of_add_le_add_right ((he.trans hb).trans_eq hsum.symm)

lemma Allocated.split {L : Family α} (ha : Allocated L P c) (hL : L ⊆ links E P) :
    ∃ A : Family α → Family α,
       (∀ e ∈ L, ∃ B ∈ P, e ∈ A B) ∧
       ∀ B ∈ P, A B ⊆ E \ B ∧ (∀ e ∈ A B, ¬ Disjoint e (verts B)) ∧
         (A B).card ≤ c B := by
  classical
  obtain ⟨f,hf,hmem⟩ := ha
  let S (B : Family α) := Finset.univ.filter (fun e : ↥L => (f e).1 = B)
  let A (B : Family α) := (S B).image Subtype.val
  refine ⟨A,?_,?_⟩
  · intro e he
    let x : ↥L := ⟨e,he⟩
    refine ⟨(f x).1,(mem_slots.mp (Finset.mem_filter.mp (hmem x)).1).1,?_⟩
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
  · intro B hB
    refine ⟨?_,?_,?_⟩
    · intro e he
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
      have hx := mem_links.mp (hL x.property)
      exact Finset.mem_sdiff.mpr ⟨hx.1,fun hh => hx.2.1 (sub_total hB hh)⟩
    · intro e he
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
      have hh : (f x).1 = B := (Finset.mem_filter.mp hx).2
      exact hh ▸ (Finset.mem_filter.mp (hmem x)).2
    · have hd : (S B).card ≤ (Finset.range (c B)).card := by
        apply Finset.card_le_card_of_injOn (fun x => (f x).2)
        · intro x hx
          have hh : (f x).1 = B := (Finset.mem_filter.mp hx).2
          have hn := (mem_slots.mp (Finset.mem_filter.mp (hmem x)).1).2
          exact Finset.mem_range.mpr (hh ▸ hn)
        · intro x hx y hy hxy
          apply hf
          exact Prod.ext ((Finset.mem_filter.mp hx).2.trans
            (Finset.mem_filter.mp hy).2.symm) hxy
      rw [Finset.card_range] at hd
      exact Finset.card_image_le.trans hd

theorem Packing.cannot_allocate (h : Packing P) (hi : Inside E P) (hd : Piece E)
    (hn : P.Nonempty) (hc : ∀ B ∈ P, Capacity E B (c B))
    (ha : Allocated (links E P) P c) : False := by
  classical
  obtain ⟨A,hl,hA⟩ := ha.split (Finset.Subset.refl _)
  have hx : ∀ B : Family α, ∃ T : Finset α,
      B ∈ P → Minimum B T ∧ IsTransversal (A B) T := by
    intro B
    by_cases hb : B ∈ P
    · obtain ⟨hs,ht,hk⟩ := hA B hb
      obtain ⟨T,hT⟩ := hc B hb (A B) hs ht hk
      exact ⟨T,fun _ => hT⟩
    · exact ⟨∅,fun h => False.elim (hb h)⟩
  obtain ⟨T,hT⟩ := Classical.axiomOfChoice hx
  have ht : ∀ B ∈ P, ∀ e ∈ B ∪ A B, (e ∩ P.biUnion T).Nonempty := by
    intro B hb e he
    have hcov : (e ∩ T B).Nonempty := by
      rcases Finset.mem_union.mp he with he | he
      · exact (hT B hb).1.1 _ he
      · exact (hT B hb).2 _ he
    obtain ⟨x,hx⟩ := hcov
    obtain ⟨hxe,hxt⟩ := Finset.mem_inter.mp hx
    exact ⟨x, Finset.mem_inter.mpr ⟨hxe,Finset.mem_biUnion.mpr ⟨B,hb,hxt⟩⟩⟩
  apply h.no_restore hi hd hn (T := P.biUnion T)
  · intro e he
    obtain ⟨B,hb,hE⟩ := mem_total.mp he
    exact ht B hb _ (Finset.mem_union_left _ hE)
  · intro e he
    obtain ⟨B,hb,hE⟩ := hl e he
    exact ht B hb _ (Finset.mem_union_right _ hE)
  · rw [h.t]
    exact Finset.card_biUnion_le.trans_eq
      (Finset.sum_congr rfl (fun B hb => (hT B hb).1.2))

/-- The strict part of Liu's Lemma 3. -/
theorem Packing.strict (h : Packing P) (hi : Inside E P) (hd : Piece E)
    (hn : P.Nonempty) (hc : ∀ B ∈ P, Capacity E B (c B)) :
    (∑ B ∈ P, c B) < (links E P).card := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_contra! hh
    apply h.cannot_allocate hi hd hn hc
    apply debit_hall h (Finset.Subset.refl _) (Nat.le_succ _) hh
    intro R hr hne
    exact ih R hr (h.mono hr.1) (fun B hb => hi B (hr.1 hb)) hne
      (fun B hb => hc B (hr.1 hb))

theorem Packing.count_lt (h : Packing P) (hi : Inside E P) (hd : Piece E)
    (hn : P.Nonempty) : P.card < (links E P).card := by
  simpa using h.strict (c := fun _ => 1) hi hd hn (fun B hb => (h.piece B hb).one E)

/-- At equality one may reserve any one incident link. -/
theorem Packing.reserve (h : Packing P) (hi : Inside E P) (hd : Piece E)
    (hc : ∀ B ∈ P, Capacity E B (c B))
    (heq : (links E P).card = (∑ B ∈ P, c B) + 1)
    (he : e ∈ links E P) :
    Allocated ((links E P).erase e) P c := by
  have hk := Finset.card_erase_add_one he
  apply debit_hall h (Finset.erase_subset e _) hk.ge (by omega)
  intro R hr hn
  exact (h.mono hr.1).strict (fun B hb => hi B (hr.1 hb)) hd hn
    (fun B hb => hc B (hr.1 hb))

end Liu757

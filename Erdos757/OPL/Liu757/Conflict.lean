module

public import OPL.Liu757.DoubleProof

@[expose] public section

/-!
# Inclusion-minimal conflicting demands
Retain a minimal subfamily of requirements missed by every minimum
of the exterior family. Its cost increment is exactly one, every
one of its rows survives every reduction, and no row is an old row.
This removes the need for separate deletion bookkeeping for duplicates.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


structure Conflict (F N : Family α) : Prop where
  fail : ¬ Can F N
  rest : ∀ e ∈ N, Can F (N.erase e)

lemma conflict_of_failure (hn : ¬ Can F N) : ∃ G ⊆ N, Conflict F G := by
  classical
  let P := N.powerset.filter (fun H => ¬Can F H)
  have hN : N ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),hn⟩
  obtain ⟨G,hg,hmin⟩ := Finset.exists_min_image P Finset.card ⟨N,hN⟩
  obtain ⟨hg,hf⟩ := Finset.mem_filter.mp hg
  have hs := Finset.mem_powerset.mp hg
  refine ⟨G,hs,hf,?_⟩
  intro e he
  by_contra hh
  have hm : G.erase e ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    ((Finset.erase_subset ..).trans hs),hh⟩
  exact (Finset.card_lt_card (Finset.erase_ssubset he)).not_ge (hmin _ hm)

lemma Conflict.nonempty (h : Conflict F N) (hc : Clean F) : N.Nonempty := by
  rcases N.eq_empty_or_nonempty with hn|hn
  · exact False.elim (h.fail (hn ▸ can_empty hc))
  exact hn

lemma Conflict.disj (h : Conflict F N) : Disjoint N F := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨T,ht,hc⟩ := h.rest e he
  apply h.fail
  refine ⟨T,ht,?_⟩
  intro g hg
  by_cases hh : g = e
  · exact ht.1 g (hh ▸ hf)
  exact hc _ (Finset.mem_erase.mpr ⟨hh,hg⟩)

lemma Conflict.rise (h : Conflict F N) (hc : Clean (F ∪ N)) : τ (F ∪ N) = τ F + 1 := by
  have hl := not_can hc h.fail
  obtain ⟨e,he⟩ := h.nonempty (hc.mono Finset.subset_union_left)
  obtain ⟨T,ht,hc'⟩ := h.rest _ he
  obtain ⟨x,hx⟩ := hc _ (Finset.mem_union_right _ he)
  have hp : IsTransversal (F ∪ N) (insert x T) := by
    apply join_covers (enlarge ht.1 (Finset.subset_insert ..))
    intro g hg
    by_cases hh : g = e
    · exact ⟨x,Finset.mem_inter.mpr ⟨hh ▸ hx,Finset.mem_insert_self ..⟩⟩
    exact enlarge hc' (Finset.subset_insert ..) _ (Finset.mem_erase.mpr ⟨hh,hg⟩)
  have hk := (tau_le hp).trans (Finset.card_insert_le ..)
  rw [ht.2] at hk
  omega

lemma Conflict.keep (h : Conflict F N) (hc : Clean (F ∪ N)) (hr : Reduces (F ∪ N) P) :
    N ⊆ total P := hr.must_use hc h.fail h.rest

lemma Conflict.new_eq (h : Conflict (del E U) N) (hc : Clean (del E U ∪ N))
    (hr : Reduces (del E U ∪ N) P) : newRows E U P = N :=
  hr.new_eq rfl h.disj (h.keep hc hr)

lemma Packing.split_new (h : Packing P) (hn : newRows E U P = N) :
    (foreign E U P).biUnion (fun B => B ∩ N) = N := by
  apply Finset.Subset.antisymm
  · exact Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right)
  · intro e he
    have hk := Finset.mem_sdiff.mp (show e ∈ newRows E U P by rw [hn]; exact he)
    obtain ⟨B,hb,hbe⟩ := mem_total.mp hk.1
    exact Finset.mem_biUnion.mpr
      ⟨B,mem_foreign.mpr ⟨hb,fun hh => hk.2 (hh hbe)⟩,Finset.mem_inter.mpr ⟨hbe,he⟩⟩

lemma Packing.sum_new (h : Packing P) (hn : newRows E U P = N) :
    ∑ B ∈ foreign E U P, (B ∩ N).card = N.card := by
  have hd : ((foreign E U P) : Set (Family α)).PairwiseDisjoint (fun B => B ∩ N) := by
    intro B hb C hc hne
    exact (h.edges (mem_foreign.mp hb).1 (mem_foreign.mp hc).1 hne).mono
      Finset.inter_subset_left Finset.inter_subset_left
  rw [←Finset.card_biUnion hd,h.split_new hn]

lemma foreign_row (hn : newRows E U P = N) (hb : B ∈ foreign E U P) : (B ∩ N).Nonempty := by
  obtain ⟨hb,hb'⟩ := mem_foreign.mp hb
  obtain ⟨e,he,he'⟩ := Finset.not_subset.mp hb'
  have heN : e ∈ N := by
    rw [←hn]
    exact Finset.mem_sdiff.mpr ⟨sub_total hb he,he'⟩
  exact ⟨e,Finset.mem_inter.mpr ⟨he,heN⟩⟩

lemma Packing.foreign_le (h : Packing P) (hn : newRows E U P = N) :
    (foreign E U P).card ≤ N.card := by
  have hh := Finset.sum_le_sum (s:=foreign E U P) (fun B hb =>
    show 1 ≤ (B ∩ N).card from Finset.card_pos.mpr (foreign_row hn hb))
  rw [h.sum_new hn] at hh
  simpa using hh

end Liu757

module

public import OPL.Liu757.Conflict

@[expose] public section

/-!
# Two or more surviving special pieces
Suppress one new demand independently in every special piece. When
there are two such pieces, the missing old rows cannot be supplied by
minima in the native pieces. At three native slots this elementary fact
already gives the improved inequality needed for the last two cases
of the three-block argument (no extra Hall argument is needed).
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


lemma Packing.each_saves (h : Packing P) (hn : ∀ B ∈ P, (B ∩ N).Nonempty) :
    τ (total P \ N) + P.card ≤ τ (total P) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert B P hb ih =>
    have hp := h.mono (Finset.subset_insert B P)
    have hh := ih hp (fun C hc => hn _ (Finset.mem_insert_of_mem hc))
    have hd : Disjoint (verts B) (verts (total P)) := by
      rw [total_verts,Finset.disjoint_biUnion_right]
      intro C hc
      exact h.disj (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hc)
        (fun eq => hb (eq ▸ hc))
    obtain ⟨e,he⟩ := hn B (Finset.mem_insert_self ..)
    obtain ⟨he,hen⟩ := Finset.mem_inter.mp he
    have hB := h.piece _ (Finset.mem_insert_self B P)
    have hsub : B \ N ⊆ B.erase e := by
      intro g hg
      obtain ⟨hg,nh⟩ := Finset.mem_sdiff.mp hg
      exact Finset.mem_erase.mpr ⟨fun eq => nh (eq ▸ hen),hg⟩
    have h₁ := (hB.clean.mono (Finset.erase_subset e B)).tau_mono hsub
    have h₂ := hB.crit _ he
    rw [total_insert,Finset.union_sdiff_distrib,tau_add hB.clean hp.clean hd,
      Finset.card_insert_of_notMem hb]
    have hk := tau_union_le (hB.clean.mono (show B \ N ⊆ B from Finset.sdiff_subset))
      (hp.clean.mono (show total P \ N ⊆ total P from Finset.sdiff_subset))
    omega

lemma foreign_native (E : Family α) (U : Finset α) (P : Collection α) :
    foreign E U P ∪ native E U P = P := by
  ext B
  simp only [mem_foreign,mem_native,Finset.mem_union]
  tauto

lemma Packing.joint_split (h : Packing P) (E : Family α) (U : Finset α) :
    τ (total (foreign E U P)) + τ (total (native E U P)) = τ (total P) := by
  have hd : Disjoint (verts (total (foreign E U P))) (verts (total (native E U P))) := by
    rw [total_verts,total_verts,Finset.disjoint_biUnion_left]
    intro B hb
    rw [Finset.disjoint_biUnion_right]
    intro C hc
    exact h.disj (mem_foreign.mp hb).1 (mem_native.mp hc).1
      (fun eq => (mem_foreign.mp hb).2 (eq ▸ (mem_native.mp hc).2))
  rw [←tau_add (h.mono (foreign_filter ..)).clean (h.mono (native_filter ..)).clean hd,
    ←total_union,foreign_native]

lemma Conflict.obstruct (h : Conflict (del E U) N) (hc : Clean (del E U ∪ N))
    (hr : Reduces (del E U ∪ N) P) (hs : 2 ≤ (foreign E U P).card) :
    ¬ Can (total (native E U P)) (missingRows E U P) := by
  rintro ⟨R,hR,hm⟩
  have hp := hr.toPacking.mono (foreign_filter E U P)
  have hk := hp.each_saves (N:=N) (fun B hb => foreign_row (h.new_eq hc hr) hb)
  obtain ⟨T,ht⟩ := (hp.clean.mono
    (show total (foreign E U P) \ N ⊆ total (foreign E U P) from Finset.sdiff_subset)).opt
  have ht' : IsTransversal (del E U) (T ∪ R) := by
    intro e he
    by_cases hh : e ∈ total P
    · rw [←foreign_native E U P,total_union] at hh
      rcases Finset.mem_union.mp hh with hf|hf
      · exact enlarge ht.1 Finset.subset_union_left _
          (Finset.mem_sdiff.mpr ⟨hf,Finset.disjoint_right.mp h.disj he⟩)
      exact enlarge hR.1 Finset.subset_union_right _ hf
    exact enlarge hm Finset.subset_union_right _ (Finset.mem_sdiff.mpr ⟨he,hh⟩)
  have hd := (tau_le ht').trans (Finset.card_union_le ..)
  rw [ht.2,hR.2] at hd
  have heq := hr.toPacking.joint_split E U
  rw [hr.same,h.rise hc] at heq
  omega

lemma Conflict.skip_one (h : Conflict (del E U) N) (hc : Clean (del E U ∪ N))
    (hr : Reduces (del E U ∪ N) P) (hs : 2 ≤ (foreign E U P).card)
    (hh : native E U P = {B}) (hj : (missingRows E U P).card ≤ 1) :
    (links E (native E U P)).card ≤ (off E U P).card ∧ 1 ≤ (missingRows E U P).card := by
  have hn := h.obstruct hc hr hs
  have hB := hr.piece B (mem_native.mp (show B ∈ native E U P by rw [hh]; simp)).1
  rw [hh,total_singleton] at hn
  have h₁ : (missingRows E U P).card ≠ 0 := fun hz =>
    hn (by rw [Finset.card_eq_zero.mp hz];exact can_empty hB.clean)
  refine ⟨Finset.card_le_card ?_, by omega⟩
  intro e he
  obtain ⟨he,hnm,ht⟩ := mem_links.mp he
  refine mem_off.mpr ⟨mem_inc.mpr ⟨he,?_⟩,ht⟩
  intro hd
  have hem : e ∈ missingRows E U P := Finset.mem_sdiff.mpr ⟨mem_del.mpr ⟨he,hd⟩,
    fun hp => hnm (hr.toPacking.inherited (native_filter ..) hp ht)⟩
  have heq : missingRows E U P = {e} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hem,fun g hg => Finset.card_le_one.mp hj _ hg _ hem⟩
  rw [hh,total_singleton] at ht
  obtain ⟨x,hxe,hx⟩ := Finset.not_disjoint_iff.mp ht
  obtain ⟨T,hT,hxt⟩ := hB.crit.available hB.clean hx
  exact hn (by rw [heq];exact can_single.mpr ⟨T,hT,⟨x,Finset.mem_inter.mpr ⟨hxe,hxt⟩⟩⟩)

lemma Amend.three_slots (ha : Amend O E Q (del E U ∪ N) U) (h : Challenge O E)
    (hr : Reduces (del E U ∪ N) P) (hs : del E U ⊂ E) (hn : Conflict (del E U) N)
    (hp : 2 ≤ (foreign E U P).card) (hl : (off E U P).card ≤ 3) :
    (∑ B ∈ native E U P, residual E Q U B) ≤ ((missingRows E U P).card : ℤ) := by
  rcases (native E U P).eq_empty_or_nonempty with he|he
  · rw [he,Finset.sum_empty]
    omega
  have hk := ha.home h hr hs he
  have hh := Finset.card_pos.mpr he
  by_cases hh' : 2 ≤ (native E U P).card
  · omega
  obtain ⟨B,hb⟩ := Finset.card_eq_one.mp (show (native E U P).card = 1 by omega)
  have hb' : B ∈ native E U P := by rw [hb];simp
  have hc := ha.home_one h hr hs hb'
  by_cases hj : 2 ≤ (missingRows E U P).card
  · rw [hb,Finset.sum_singleton]; omega
  obtain ⟨h₁,h₂⟩ := hn.skip_one ha.admiss.clean hr hp hb (by omega)
  have hR := hr.toPacking.mono (native_filter E U P)
  have hm := hR.norm_charge (native_inside hs P) h.piece
    (fun _ hb => ha.good h ((sub_total (mem_native.mp hb).1).trans hr.sub) (hR.piece _ hb)) he
  rw [hR.residual_native (native_sub ..)]
  omega

end Liu757

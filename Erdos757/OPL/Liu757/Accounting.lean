module

public import OPL.Liu757.Capacity

@[expose] public section

/-!
# Deletion and reduction accounting
Peilin Liu, §2, equations (delete) and (replace).  Besides the
uniform bound, the proof retains the exact number of surviving
pieces, charged contacts, redundant edge fees, and isolates.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E B F G A : Family α}
  {I : Finset α} {P : Collection α} {c : Family α → ℕ}

lemma Packing.costs (h : Packing P) (hi : Inside E P) (hd : Piece E)
    (hg : ∀ B ∈ P, Good O B) :
    ∃ c : Family α → ℕ, (∀ B ∈ P, 1 ≤ c B ∧ c B ≤ 3 ∧ Capacity E B (c B)) ∧
      2 * Liu757.pot O (total P) + P.card ≤
        ((∑ B ∈ P, c B : ℕ) : ℤ) + ((pos (E \ total P) (verts (total P))).card : ℤ) +
        score E (merged O P) := by
  classical
  have ha : ∀ B : Family α, ∃ n : ℕ, B ∈ P →
      (1 ≤ n ∧ n ≤ 3 ∧ Capacity E B n) ∧
      2 * Liu757.pot O B + 1 ≤ (n : ℤ) + (ports E B).card + score E (layout O B) := by
    intro B
    by_cases hb : B ∈ P
    · obtain ⟨n,h₁,h₂,hcap,hcost⟩ :=
        (hg B hb).capacity (hi B hb) hd (h.piece B hb)
      have hk := idle_account (hi B hb).1 O
      unfold excess at hcost
      exact ⟨n,fun _ => ⟨⟨h₁,h₂,hcap⟩,by omega⟩⟩
    exact ⟨0,fun h => False.elim (hb h)⟩
  obtain ⟨c,hc⟩ := Classical.axiomOfChoice ha
  refine ⟨c,fun B hb => (hc B hb).1,?_⟩
  have hsum := Finset.sum_le_sum (s := P) (fun B hb => (hc B hb).2)
  rw [h.pot,← h.total_ports,h.merged_score]
  simpa only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
    ← Finset.mul_sum,Nat.cast_sum] using hsum

theorem Packing.charge (h : Packing P) (hi : Inside E P) (hd : Piece E)
    (hg : ∀ B ∈ P, Good O B) (hn : P.Nonempty) :
    2 * Liu757.pot O (total P) + P.card + 1 ≤
      ((links E P).card : ℤ) + (pos (E \ total P) (verts (total P))).card +
        score E (merged O P) := by
  obtain ⟨c,hc,hpay⟩ := h.costs hi hd hg
  have hk := h.strict hi hd hn (fun _ hb => (hc _ hb).2.2)
  omega

theorem Packing.account (h : Packing P) (hi : Inside E P) (hd : Piece E)
    (hg : ∀ B ∈ P, Good O B) (hn : P.Nonempty)
    (ha : Layout O E A) (hdis : Disjoint (verts A) (verts (total P))) :
    2 * Liu757.pot O (total P) - L O E + score E A + P.card + 1 ≤
      ((links E P).card : ℤ) + (pos (E \ total P) (verts (total P))).card := by
  have hk := h.charge hi hd hg hn
  have hl := h.score_le hi ha hdis
  rw [← h.merged_score] at hl
  omega

lemma Reduces.link_cost (h : Reduces F P) (E : Family α) :
    (links E P).card ≤ (Inc (E \ F) (verts F)).card + (F \ total P).card := by
  apply le_trans _ (Finset.card_union_le ..)
  apply Finset.card_le_card
  intro e he
  obtain ⟨he,hn,hc⟩ := mem_links.mp he
  by_cases hf : e ∈ F
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hf,hn⟩)
  exact Finset.mem_union_left _ (mem_inc.mpr ⟨Finset.mem_sdiff.mpr ⟨he,hf⟩,
    fun hd => hc (hd.mono_right (verts_mono h.sub))⟩)

lemma Reduces.pos_cost (h : Reduces F P) (ha : Admiss O F) (E : Family α) :
    (pos (E \ total P) (verts (total P))).card ≤
      (pos (E \ F) (verts F)).card + 3 * (F \ total P).card := by
  have hs : E \ total P ⊆ (E \ F) ∪ (F \ total P) := by
    intro e he
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
    by_cases hf : e ∈ F
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hf,hn⟩)
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,hf⟩)
  have hk := Finset.card_le_card (pos_mono hs (verts_mono h.sub))
  rw [pos_edges] at hk
  exact (hk.trans (Finset.card_union_le ..)).trans (Nat.add_le_add_left
    ((ha.mono (show F \ total P ⊆ F from Finset.sdiff_subset)).pos_bound _) _)

theorem Challenge.account (h : Challenge O E) (hf : F ⊂ E) (hp : Reduces F P)
    (hn : P.Nonempty) (ha : Layout O E A) (hdis : Disjoint (verts A) (verts (total P))) :
    2 * Liu757.pot O F - L O E + score E A + P.card + 1 +
      4 * ((verts F \ verts (total P)).card : ℤ) + 2 * bill O (F \ total P) ≤
      ((Inc (E \ F) (verts F)).card : ℤ) + (pos (E \ F) (verts F)).card +
        4 * (F \ total P).card := by
  have hi := reduces_inside hp hf
  have hk := hp.toPacking.account hi h.piece
    (fun B hb => h.sub (hi _ hb) (hp.piece _ hb)) hn ha hdis
  have hn' := pot_reduction O hp.sub hp.same
  have hl := hp.link_cost E
  have hvl := hp.pos_cost (h.admiss.mono hf.1) E
  omega

lemma Reduces.empty_pot (h : Reduces F P) (he : P = ∅) (O : Family α) :
    Liu757.pot O F ≤ 0 := by
  subst P
  have ht := h.same
  simp only [total_empty,tau_empty] at ht
  unfold Liu757.pot potOn
  omega

/-- The deletion inequality with any supplied upper bounds q and i.
The zero-piece case needs no positivity of either bound. -/
theorem Challenge.delete (h : Challenge O E) (hf : F ⊂ E)
    (ha : Layout O E A) (hdis : Disjoint (verts A) (verts F)) {q i : ℕ}
    (hq : (Inc (E \ F) (verts F)).card ≤ q) (hi : (pos (E \ F) (verts F)).card ≤ i)
    (hqi : 2 ≤ q + i) :
    excess O E + score E A + 2 * (Liu757.pot O F - Liu757.pot O E) + 2 ≤ (q : ℤ) + i := by
  unfold excess
  obtain ⟨P,hp⟩ := (h.admiss.clean.mono hf.1).reduce
  rcases P.eq_empty_or_nonempty with he|hn
  · have hk := hp.empty_pot he O
    have hl := ha.le
    omega
  · have hk := h.account hf hp hn ha (hdis.mono_right (verts_mono hp.sub))
    have h₁ := Finset.card_pos.mpr hn
    have h₂ := bill_lower O (F \ total P)
    omega

theorem Challenge.delete_plain (h : Challenge O E) (hf : F ⊂ E) {q i : ℕ}
    (hq : (Inc (E \ F) (verts F)).card ≤ q) (hi : (pos (E \ F) (verts F)).card ≤ i)
    (hqi : 2 ≤ q + i) : excess O E + 2 * (Liu757.pot O F - Liu757.pot O E) + 2 ≤ (q : ℤ) + i := by
  simpa [score] using h.delete hf (Layout.empty O E) (by simp [verts]) hq hi hqi

end Liu757

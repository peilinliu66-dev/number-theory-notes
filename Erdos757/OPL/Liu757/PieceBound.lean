module

public import OPL.Liu757.StrictHall

@[expose] public section

/-!
# The edge budget of a piece
Strict matching, not any conjecture on ordinary triples, is enough
for this bound on the cover number of an arbitrary piece.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {E B F : Family α}
  {P : Collection α} {e : Finset α} {c : Family α → ℕ}

lemma reduces_inside (h : Reduces F P) (hs : F ⊂ E) : Inside E P := by
  intro B hb
  exact Finset.ssubset_iff_of_subset ((sub_total hb).trans (h.sub.trans hs.1)) |>.mpr (by
    obtain ⟨e,he,hef⟩ := (Finset.ssubset_iff_of_subset hs.1).mp hs
    exact ⟨e,he,fun hbe => hef (h.sub (sub_total hb hbe))⟩)

lemma Packing.bound (h : Packing P) (hi : Inside E P) (hd : Piece E)
    (hn : P.Nonempty) (hc : ∀ B ∈ P, Capacity E B (c B)) :
    (∑ B ∈ P, c B) + (total P).card < E.card := by
  have hk := h.strict hi hd hn hc
  have hl : links E P ⊆ E \ total P := fun _ he =>
    Finset.mem_sdiff.mpr ⟨(mem_links.mp he).1,(mem_links.mp he).2.1⟩
  have hh := hk.trans_le (Finset.card_le_card hl)
  exact (Nat.add_lt_add_right hh _).trans_eq (Finset.card_sdiff_add_card_eq_card hi.sub)

theorem Packing.bound_one (h : Packing P) (hi : Inside E P) (hd : Piece E)
    (hn : P.Nonempty) : P.card + (total P).card < E.card := by
  simpa using h.bound (c := fun _ => 1) hi hd hn (fun B hb => (h.piece B hb).one E)

lemma Packing.local_sum (h : Packing P)
    (hlocal : ∀ B ∈ P, 2 * τ B ≤ B.card + 1) :
    2 * τ (total P) ≤ (total P).card + P.card := by
  have hs := Finset.sum_le_sum hlocal
  rw [h.t,h.m,Finset.mul_sum]
  simpa only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] using hs

/-- The bound immediately after Liu's strict matching lemma. -/
theorem Piece.twice (h : Piece E) : 2 * τ E ≤ E.card + 1 := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    obtain ⟨e,he⟩ := h.ne
    obtain ⟨P,hp⟩ := (h.clean.mono (Finset.erase_subset e E)).reduce
    have hsave := h.crit.save h.clean he
    have heq := hp.same
    have hi := reduces_inside hp (Finset.erase_ssubset he)
    have hlocal := hp.local_sum (fun B hb => ih B (hi B hb) (hp.piece B hb))
    rcases P.eq_empty_or_nonempty with rfl|hn
    · have hecard := Finset.card_pos.mpr h.ne
      simp only [total_empty,tau_empty] at heq
      omega
    · have hbound := hp.bound_one hi h hn
      omega

lemma Packing.twice (h : Packing P) :
    2 * τ (total P) ≤ (total P).card + P.card :=
  h.local_sum (fun B hb => (h.piece B hb).twice)

theorem First.dense (h : First E) :
    6 * (verts E).card < 7 * E.card + 9 := by
  have h₁ := h.piece.twice
  have h₂ := h.fail
  unfold Priced at h₂
  omega

theorem First.at_most_five (h : First E) {x : α} (hx : x ∈ verts E) :
    deg E x ≤ 5 := by
  by_contra hh
  have hdeg : (Inc E {x}).card = deg E x := by
    unfold Inc deg
    simp [Finset.disjoint_singleton_right]
  have hm := inc_card_add_del E {x}
  apply h.notCheap
  refine ⟨{x},{x},Finset.singleton_subset_iff.mpr hx,Finset.singleton_nonempty x,?_,?_⟩
  · intro e _ he
    obtain ⟨y,hy,hxy⟩ := Finset.not_disjoint_iff.mp he
    exact ⟨y, Finset.mem_inter.mpr ⟨hy,hxy⟩⟩
  · rw [Finset.card_singleton]
    omega

end Liu757

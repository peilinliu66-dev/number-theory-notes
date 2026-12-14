module

public import OPL.Liu757.Core

@[expose] public section

/-!
# Minimal-counterexample reduction for the transversal bound
The inequality part of the reduction at the start of Peilin Liu's
supplementary note. Isolated vertices can always be restored with full
weight. A scored block only needs to provide seven deletable vertices
and a three-point cover of their incident edges, not the equality case.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {E F G : Family α} {T U : Finset α}

def Priced (E : Family α) : Prop :=
  9 * τ E ≤ 3 * (verts E).card + E.card

def PTwo (E : Family α) : Prop :=
  9 * τ E ≤ 2 * (verts E).card + 2 * E.card + 2

def Strip (E : Family α) (U T : Finset α) : Prop :=
  ∀ e ∈ E, ¬ Disjoint e U → (e ∩ T).Nonempty

def Cheap (E : Family α) : Prop :=
  ∃ U T : Finset α, U ⊆ verts E ∧ U.Nonempty ∧ Strip E U T ∧
    9 * T.card + (del E U).card ≤ 3 * U.card + E.card

theorem Strip.tau (h : Strip E U T) (hc : Clean E) : τ E ≤ τ (del E U) + T.card := by
  obtain ⟨S,hS⟩ := (hc.mono (del_subset E U)).opt
  have hk : IsTransversal E (S ∪ T) := by
    intro e he
    by_cases hd : Disjoint e U
    · obtain ⟨x,hx⟩ := hS.1 e (mem_del.mpr ⟨he,hd⟩)
      exact ⟨x,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
        Finset.mem_union_left _ (Finset.mem_inter.mp hx).2⟩⟩
    · obtain ⟨x,hx⟩ := h e he hd
      exact ⟨x,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
        Finset.mem_union_right _ (Finset.mem_inter.mp hx).2⟩⟩
  exact (tau_le hk).trans ((Finset.card_union_le S T).trans_eq (by rw [hS.2]))

theorem verts_del_card (hU : U ⊆ verts E) :
    (verts (del E U)).card + U.card ≤ (verts E).card := by
  have hu := Finset.union_subset (verts_mono (del_subset E U)) hU
  rw [← Finset.card_union_of_disjoint (verts_del_disjoint E U)]
  exact Finset.card_le_card hu

theorem del_lt (hU : U ⊆ verts E) (hne : U.Nonempty) :
    (del E U).card < E.card := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨e,he,hxe⟩ := mem_verts.mp (hU hx)
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (del_subset E U)).mpr
    ⟨e,he,fun hd => Finset.disjoint_left.mp (mem_del.mp hd).2 hxe hx⟩)

theorem Priced.extend (h : Priced (del E U)) (hc : Clean E) (hU : U ⊆ verts E)
    (hs : Strip E U T) (hk : 9 * T.card + (del E U).card ≤ 3 * U.card + E.card) :
    Priced E := by
  have ha := hs.tau hc
  have hb := verts_del_card hU
  unfold Priced at *
  omega

theorem Priced.of_ptwo (h : PTwo E) (hQ : InQ E) (hne : E.Nonempty) : Priced E := by
  have hg := hQ.gap E (Finset.Subset.refl _) hne
  unfold PTwo at h
  unfold Priced
  omega

theorem Priced.of_parts (hF : F ⊆ E) (hdis : Disjoint (verts F) (verts (E \ F)))
    (hc : Clean E) (ha : Priced F) (hb : Priced (E \ F)) : Priced E := by
  have ht := tau_add (hc.mono hF) (hc.mono (show E \ F ⊆ E from Finset.sdiff_subset)) hdis
  have hv := verts_union F (E \ F)
  rw [Finset.union_sdiff_of_subset hF] at ht hv
  have hv' := congrArg Finset.card hv
  rw [Finset.card_union_of_disjoint hdis] at hv'
  have hm := Finset.card_sdiff_add_card_eq_card hF
  unfold Priced at *
  omega

def PieceGoal (α : Type*) [DecidableEq α] : Prop :=
  ∀ E : Family α, InQ E → Piece E → ¬ Cheap E → PTwo E

/-- A first failure is a critical, connected, irreducible piece. -/
structure First (E : Family α) : Prop where
  hQ : InQ E
  piece : Piece E
  notCheap : ¬ Cheap E
  ih : ∀ F : Family α, F.card < E.card → InQ F → Priced F
  fail : ¬ Priced E

theorem first_of_min (hQ : InQ E)
    (ih : ∀ F : Family α, F.card < E.card → InQ F → Priced F)
    (hn : ¬ Priced E) : First E := by
  have hne : E.Nonempty := by
    rcases E.eq_empty_or_nonempty with he|he
    · subst E; exact False.elim (hn (by simp [Priced]))
    · exact he
  have hc := hQ.clean
  have hcrit : Critical E := by
    intro e he
    by_contra hlt
    have hsub := Finset.erase_subset e E
    have hat := ih (E.erase e) (Finset.card_erase_lt_of_mem he) (hQ.mono hsub)
    have hv := Finset.card_le_card (verts_mono hsub)
    have hm := Finset.card_le_card hsub
    apply hn
    unfold Priced at *
    omega
  have hj : Joined E := by
    intro F hF ha hb hd
    have hm := Finset.card_sdiff_add_card_eq_card hF
    have ha' := Finset.card_pos.mpr ha
    have hb' := Finset.card_pos.mpr hb
    exact hn (Priced.of_parts hF hd hc (ih F (by omega) (hQ.mono hF))
      (ih (E \ F) (by omega) (hQ.mono Finset.sdiff_subset)))
  refine ⟨hQ,⟨hne,hc,hcrit,hj⟩,?_,ih,hn⟩
  rintro ⟨U,T,hU,hune,hs,hk⟩
  exact hn ((ih (del E U) (del_lt hU hune) (hQ.mono (del_subset E U))).extend hc hU hs hk)

theorem priced_of_no_first (h : ∀ F : Family α, First F → False)
    (hQ : InQ E) : Priced E := by
  induction hm : E.card using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    by_contra hn
    exact h E (first_of_min hQ
      (fun F hlt hF => ih F.card (hm ▸ hlt) hF rfl) hn)

theorem priced_of_pieceGoal (h : PieceGoal α) (hQ : InQ E) : Priced E := by
  apply priced_of_no_first _ hQ
  exact fun F hF => hF.fail (Priced.of_ptwo (h F hF.hQ hF.piece hF.notCheap)
    hF.hQ hF.piece.ne)

/-- Isolated vertices are allowed, including the empty ground set. -/
theorem Priced.ground (hp : Priced E) (hc : Clean E) (hu : verts E ⊆ U) :
    ∃ T ⊆ U, IsTransversal E T ∧ 9 * T.card ≤ 3 * U.card + E.card := by
  obtain ⟨T,hT⟩ := hc.opt
  refine ⟨T,hT.sub.trans hu,hT.1,?_⟩
  rw [hT.2]
  exact hp.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Finset.card_le_card hu)) _)

end Liu757

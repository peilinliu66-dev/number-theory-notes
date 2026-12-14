module

public import OPL.Liu757.Reduction

@[expose] public section

/-!
# Reducing a family to disjoint critical components
No uniformity hypothesis is used here. Consequently all of the assertions
apply in particular to pairs, marked triples and singletons.
-/

namespace Liu757

open OpenProblemsLab.HY

abbrev Collection (α : Type*) := Finset (Family α)

variable {α : Type*} [DecidableEq α]
variable {E F G : Family α} {P P' R : Collection α} {e : Finset α}

def total (P : Collection α) : Family α := P.biUnion id

lemma mem_total : e ∈ total P ↔ ∃ F ∈ P, e ∈ F := by simp [total]

lemma total_mono (h : P ⊆ R) : total P ⊆ total R := by
  intro e he
  obtain ⟨F,hF,hf⟩ := mem_total.mp he
  exact mem_total.mpr ⟨F,h hF,hf⟩

lemma sub_total (hF : F ∈ P) : F ⊆ total P :=
  Finset.subset_biUnion_of_mem id hF

lemma total_verts (P : Collection α) : verts (total P) = P.biUnion verts := by
  ext x
  simp only [mem_verts, mem_total, Finset.mem_biUnion]
  constructor
  · rintro ⟨e,⟨B,hb,he⟩,hx⟩
    exact ⟨B,hb,e,he,hx⟩
  · rintro ⟨B,hb,e,he,hx⟩
    exact ⟨e,⟨B,hb,he⟩,hx⟩

@[simp] lemma total_empty : total (∅ : Collection α) = ∅ := by simp [total]
@[simp] lemma total_singleton (E : Family α) : total {E} = E := by simp [total]
@[simp] lemma total_insert (E : Family α) (P : Collection α) :
    total (insert E P) = E ∪ total P := by simp [total,Finset.biUnion_insert]
lemma total_union (P R : Collection α) : total (P ∪ R) = total P ∪ total R :=
  Finset.union_biUnion

structure Packing (P : Collection α) : Prop where
  piece : ∀ B ∈ P, Piece B
  disj : (P : Set (Family α)).PairwiseDisjoint verts

lemma Packing.mono (h : Packing P) (hu : R ⊆ P) : Packing R :=
  ⟨fun B hb => h.piece B (hu hb), fun _ hi _ hj => h.disj (hu hi) (hu hj)⟩

lemma Packing.empty : Packing (∅ : Collection α) :=
  ⟨by simp,by simp⟩

lemma Piece.singleton (h : Piece F) : Packing {F} := by
  refine ⟨by simpa,?_⟩
  intro i hi j hj hne
  exact False.elim (hne ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm))

lemma Packing.clean (h : Packing P) : Clean (total P) := by
  intro e he
  obtain ⟨F,hF,hf⟩ := mem_total.mp he
  exact (h.piece F hF).clean e hf

lemma Packing.edges (h : Packing P) : (P : Set (Family α)).PairwiseDisjoint id := by
  intro F hF G hG hne
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨x,hx⟩ := (h.piece F hF).clean _ he
  exact Finset.disjoint_left.mp (h.disj hF hG hne) (subset_verts he hx) (subset_verts hf hx)

lemma Packing.n (h : Packing P) : (verts (total P)).card = ∑ F ∈ P, (verts F).card := by
  rw [total_verts,Finset.card_biUnion h.disj]

lemma Packing.m (h : Packing P) : (total P).card = ∑ F ∈ P, F.card :=
  Finset.card_biUnion h.edges

lemma Packing.t (h : Packing P) : τ (total P) = ∑ F ∈ P, τ F := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert F P hf ih =>
    have hp := h.mono (Finset.subset_insert F P)
    have hd : Disjoint (verts F) (verts (total P)) := by
      rw [total_verts, Finset.disjoint_biUnion_right]
      intro G hg
      exact h.disj (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hg)
        (fun eq => hf (eq ▸ hg))
    rw [total_insert,tau_add (h.piece _ (Finset.mem_insert_self ..)).clean hp.clean hd,
      ih hp,Finset.sum_insert hf]

lemma Packing.union (hP : Packing P) (hR : Packing R)
    (hd : Disjoint (verts (total P)) (verts (total R))) : Packing (P ∪ R) := by
  refine ⟨?_,?_⟩
  · intro B hb
    rcases Finset.mem_union.mp hb with hb | hb
    · exact hP.piece _ hb
    · exact hR.piece _ hb
  · intro F hf G hg hne
    rcases Finset.mem_union.mp hf with hf | hf <;>
      rcases Finset.mem_union.mp hg with hg | hg
    · exact hP.disj hf hg hne
    · exact hd.mono (verts_mono (sub_total hf)) (verts_mono (sub_total hg))
    · exact hd.symm.mono (verts_mono (sub_total hf)) (verts_mono (sub_total hg))
    · exact hR.disj hf hg hne

structure Reduces (E : Family α) (P : Collection α) : Prop extends Packing P where
  sub : total P ⊆ E
  same : τ (total P) = τ E

theorem Clean.reduce (hc : Clean E) : ∃ P, Reduces E P := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with h0 | he
    · subst E
      exact ⟨∅,Packing.empty,by simp,by simp⟩
    by_cases hcrit : Critical E
    · by_cases hj : Joined E
      · have hpiece : Piece E := ⟨he,hc,hcrit,hj⟩
        exact ⟨{E},hpiece.singleton,by simp,by simp⟩
      unfold Joined at hj
      push Not at hj
      obtain ⟨F,hf,hfn,hgn,hd⟩ := hj
      have hss : F ⊂ E := (Finset.ssubset_iff_of_subset hf).mpr (by
        obtain ⟨e,he'⟩ := hgn
        exact ⟨e,Finset.mem_sdiff.mp he'⟩)
      obtain ⟨P,hp⟩ := ih F hss (hc.mono hf)
      obtain ⟨R,hr⟩ := ih _ (Finset.sdiff_ssubset hf hfn) (hc.mono Finset.sdiff_subset)
      have hd' := hd.mono (verts_mono hp.sub) (verts_mono hr.sub)
      refine ⟨P ∪ R,hp.toPacking.union hr.toPacking hd',?_,?_⟩
      · rw [total_union]
        exact Finset.union_subset (hp.sub.trans hf) (hr.sub.trans Finset.sdiff_subset)
      · rw [total_union,tau_add hp.clean hr.clean hd',hp.same,hr.same,
          ← tau_add (hc.mono hf) (hc.mono Finset.sdiff_subset) hd,Finset.union_sdiff_of_subset hf]
    · unfold Critical at hcrit
      push Not at hcrit
      obtain ⟨e,he,ge⟩ := hcrit
      have hsub := Finset.erase_subset e E
      obtain ⟨P,hp⟩ := ih _ (Finset.erase_ssubset he) (hc.mono hsub)
      exact ⟨P,hp.toPacking,hp.sub.trans hsub,hp.same.trans ((hc.tau_mono hsub).antisymm ge)⟩

end Liu757

module

public import OPL.Liu757.Pieces
public import OPL.Liu757.Blocks

@[expose] public section

/-!
# Links and capacities in a critical piece
Peilin Liu, *Five ninths*, §2.  A link is one edge; contact multiplicity
is irrelevant when a link is matched to a slot.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {E B F : Family α}
  {P R : Collection α} {e : Finset α}

def links (E : Family α) (P : Collection α) : Family α :=
  Inc (E \ total P) (verts (total P))

lemma mem_links : e ∈ links E P ↔ e ∈ E ∧ e ∉ total P ∧ ¬ Disjoint e (verts (total P)) := by
  simp only [links, mem_inc, Finset.mem_sdiff, and_assoc]

lemma touches : ¬ Disjoint e (verts (total P)) ↔ ∃ B ∈ P, ¬ Disjoint e (verts B) := by
  rw [total_verts, Finset.disjoint_biUnion_right]
  push Not
  rfl

lemma Packing.inherited (h : Packing P) (hr : R ⊆ P) (he : e ∈ total P)
    (hc : ¬ Disjoint e (verts (total R))) : e ∈ total R := by
  obtain ⟨B,hB,hb⟩ := mem_total.mp he
  obtain ⟨F,hF,hf⟩ := touches.mp hc
  have heq : B = F := by
    by_contra hn
    exact hf ((h.disj hB (hr hF) hn).mono_left (subset_verts hb))
  exact mem_total.mpr ⟨B,heq ▸ hF,hb⟩

lemma Packing.links_mono (h : Packing P) (hr : R ⊆ P) : links E R ⊆ links E P := by
  intro e he
  obtain ⟨ha,hb,hc⟩ := mem_links.mp he
  exact mem_links.mpr ⟨ha,fun hd => hb (h.inherited hr hd hc),
    fun hd => hc (hd.mono_right (verts_mono (total_mono hr)))⟩

lemma links_live (h : Joined E) (hs : B ⊂ E) (hb : B.Nonempty) :
    ∃ e ∈ E, e ∉ B ∧ ¬ Disjoint e (verts B) := by
  have hn : (E \ B).Nonempty := by
    obtain ⟨e,he,hbe⟩ := (Finset.ssubset_iff_of_subset hs.1).mp hs
    exact ⟨e,Finset.mem_sdiff.mpr ⟨he,hbe⟩⟩
  obtain ⟨x,hx,hxe⟩ := Finset.not_disjoint_iff.mp (h B hs.1 hb hn)
  obtain ⟨e,he,hxe'⟩ := mem_verts.mp hxe
  exact ⟨e,(Finset.mem_sdiff.mp he).1,(Finset.mem_sdiff.mp he).2,
    Finset.not_disjoint_iff.mpr ⟨x,hxe',hx⟩⟩

def Inside (E : Family α) (P : Collection α) : Prop :=
  ∀ B ∈ P, B ⊂ E

lemma Inside.sub (h : Inside E P) : total P ⊆ E := by
  intro e he
  obtain ⟨B,hB,hb⟩ := mem_total.mp he
  exact (h B hB).1 hb

lemma Packing.links_ne (h : Packing P) (hi : Inside E P)
    (hj : Joined E) (hn : P.Nonempty) : (links E P).Nonempty := by
  obtain ⟨B,hB⟩ := hn
  obtain ⟨e,he,heB,hc⟩ := links_live hj (hi B hB) (h.piece B hB).ne
  refine ⟨e,mem_links.mpr ⟨he,?_,touches.mpr ⟨B,hB,hc⟩⟩⟩
  intro hen
  have hh := h.inherited (Finset.singleton_subset_iff.mpr hB) hen (by simpa)
  exact heB (by simpa using hh)

def Capacity (E B : Family α) (n : ℕ) : Prop :=
  ∀ L : Family α, L ⊆ E \ B → (∀ e ∈ L, ¬ Disjoint e (verts B)) →
    L.card ≤ n → ∃ T, Minimum B T ∧ IsTransversal L T

lemma capacity_mono {m n : ℕ} (h : Capacity E B n) (hle : m ≤ n) : Capacity E B m :=
  fun L hs hc hk => h L hs hc (hk.trans hle)

lemma Piece.one (h : Piece B) (E : Family α) : Capacity E B 1 := by
  intro L _ hc hk
  rcases L.eq_empty_or_nonempty with rfl|⟨e,he⟩
  · obtain ⟨T,ht⟩ := h.clean.opt
    exact ⟨T,ht,by intro f hf; simp at hf⟩
  obtain ⟨x,hxe,hx⟩ := Finset.not_disjoint_iff.mp (hc e he)
  obtain ⟨T,ht,hxt⟩ := h.crit.available h.clean hx
  refine ⟨T,ht,?_⟩
  intro f hf
  have hfg := Finset.card_le_one_iff.mp hk hf he
  subst f
  exact ⟨x,Finset.mem_inter.mpr ⟨hxe,hxt⟩⟩

lemma Piece.two (h : Piece B) (hp : PairCompatible B) (E : Family α) : Capacity E B 2 := by
  intro L hs hc hk
  by_cases h1 : L.card ≤ 1
  · exact h.one E L hs hc h1
  obtain ⟨e,f,_,rfl⟩ := Finset.card_eq_two.mp (show L.card = 2 by omega)
  obtain ⟨x,hxe,hx⟩ := Finset.not_disjoint_iff.mp (hc e (by simp))
  obtain ⟨y,hyf,hy⟩ := Finset.not_disjoint_iff.mp (hc f (by simp))
  obtain ⟨T,ht,hxt,hyt⟩ := hp x hx y hy
  refine ⟨T,ht,?_⟩
  intro g hg
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl|rfl
  · exact ⟨x,Finset.mem_inter.mpr ⟨hxe,hxt⟩⟩
  · exact ⟨y,Finset.mem_inter.mpr ⟨hyf,hyt⟩⟩

/-- Minima on proper subpieces cannot already pay for every incident link.
Otherwise any saving on a link could be repaired without increasing its size. -/
theorem Packing.no_restore (h : Packing P) (hi : Inside E P)
    (hd : Piece E) (hn : P.Nonempty) {T : Finset α}
    (ht : IsTransversal (total P) T) (hl : IsTransversal (links E P) T)
    (hk : T.card ≤ τ (total P)) : False := by
  obtain ⟨e,he⟩ := h.links_ne hi hd.joined hn
  obtain ⟨heE,heB,_⟩ := mem_links.mp he
  obtain ⟨U,hU,hc,_⟩ := hd.crit.saving hd.clean heE
  have hm : total P ⊆ E.erase e := by
    intro f hf
    exact Finset.mem_erase.mpr ⟨fun heq => heB (heq ▸ hf),hi.sub hf⟩
  have hu := tau_le (hU.1.mono hm).inter_verts
  have hs : IsTransversal E ((U \ verts (total P)) ∪ T) := by
    intro f hf
    by_cases hin : f ∈ total P
    · obtain ⟨x,hx⟩ := ht f hin
      exact ⟨x,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
        Finset.mem_union_right _ (Finset.mem_inter.mp hx).2⟩⟩
    by_cases hact : ¬ Disjoint f (verts (total P))
    · obtain ⟨x,hx⟩ := hl f (mem_links.mpr ⟨hf,hin,hact⟩)
      exact ⟨x,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
        Finset.mem_union_right _ (Finset.mem_inter.mp hx).2⟩⟩
    have hfe : f ≠ e := fun heq => hact (heq ▸ (mem_links.mp he).2.2)
    obtain ⟨x,hx⟩ := hU.1 f (Finset.mem_erase.mpr ⟨hfe,hf⟩)
    obtain ⟨hxf,hxu⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨hxf,Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨hxu,Finset.disjoint_left.mp (not_not.mp hact) hxf⟩)⟩⟩
  have hb := (tau_le hs).trans (Finset.card_union_le _ _)
  have hx := Finset.card_sdiff_add_card_inter U (verts (total P))
  omega

end Liu757

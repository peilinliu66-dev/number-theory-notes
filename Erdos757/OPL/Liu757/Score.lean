module

public import OPL.Liu757.Position

@[expose] public section

/-!
# Block accounting, independent of a choice of labels for an interior
Every embedding of a base table uses exactly sixteen incidences in
its seven-point interior, so the credit depends only on this interior.
A layout is allowed to contain zero-credit interiors.  This harmless
convention lets one transfer a layout without filtering.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E B F G A A' : Family α}
  {I J : Finset α} {P : Collection α}

theorem Block.sixteen (t : Fin 3) : ∑ e ∈ base t, (e ∩ interior).card = 16 := by
  revert t
  decide +kernel

theorem Block.image_sixteen {g : Fin 9 → α} (hg : Function.Injective g) (t : Fin 3) :
    (pos (edges g t) (inside g)).card = 16 := by
  rw [pos_left,edges,Finset.sum_image (Finset.image_injective hg).injOn]
  refine (Finset.sum_congr (s₂ := base t) (g := fun e => (e ∩ interior).card) rfl ?_).trans
    (sixteen t)
  intro e _
  rw [inside, ← Finset.image_inter _ _ hg, Finset.card_image_of_injective _ hg]

def Fits (O E : Family α) (I : Finset α) : Prop :=
  ∃ t : Fin 3, ∃ g : Fin 9 → α, Function.Injective g ∧
    Block.edges g t ⊆ E ∩ O ∧ I = Block.inside g

lemma Fits.mono (h : Fits O F I) (hs : F ∩ O ⊆ E ∩ G) : Fits G E I := by
  obtain ⟨t,g,hg,he,hi⟩ := h
  exact ⟨t,g,hg,he.trans hs,hi⟩

lemma Fits.bound (h : Fits O E I) :
    I ⊆ verts E ∧ I.card = 7 ∧ 16 ≤ (pos E I).card := by
  obtain ⟨t,g,hg,he,rfl⟩ := h
  have hb : Block.edges g t ⊆ E := he.trans Finset.inter_subset_left
  have hr := Block.removable hg hb
  exact ⟨hr.used,hr.seven,(Block.image_sixteen hg t).symm.le.trans
    (Finset.card_le_card (pos_mono hb (Finset.Subset.refl _)))⟩

lemma Fits.sub (h : Fits O E I) : I ⊆ verts E := h.bound.1
lemma Fits.seven (h : Fits O E I) : I.card = 7 := h.bound.2.1
lemma Fits.nonempty (h : Fits O E I) : I.Nonempty := Finset.card_pos.mp (by rw [h.seven]; decide)
lemma Fits.inc (h : Fits O E I) : 16 ≤ (pos E I).card := h.bound.2.2

def credit (E : Family α) (I : Finset α) : ℕ := 18 - (pos E I).card

lemma Fits.max_credit (h : Fits O E I) : credit E I ≤ 2 := by
  have := h.inc
  unfold credit
  omega

lemma Fits.small (h : Fits O E I) (hc : 0 < credit E I) : (Inc E I).card ≤ 7 := by
  obtain ⟨t,g,hg,he,rfl⟩ := h
  have hb : Block.edges g t ⊆ E := he.trans Finset.inter_subset_left
  have hr := Block.removable hg hb
  have h₁ := pos_diff hb (Block.inside g)
  rw [Block.image_sixteen hg] at h₁
  have h₂ := inc_le_pos (E \ Block.edges g t) (Block.inside g)
  have h₃ : Inc E (Block.inside g) ⊆
      Inc (E \ Block.edges g t) (Block.inside g) ∪ Block.edges g t := by
    intro e he'
    obtain ⟨he'',hd⟩ := mem_inc.mp he'
    by_cases hk : e ∈ Block.edges g t
    · exact Finset.mem_union_right _ hk
    · exact Finset.mem_union_left _ (mem_inc.mpr ⟨Finset.mem_sdiff.mpr ⟨he'',hk⟩,hd⟩)
  have h₄ := (Finset.card_le_card h₃).trans (Finset.card_union_le ..)
  have h₅ := hr.six
  unfold credit at hc
  omega

lemma Bare.credit_zero (hb : Bare E) (h : Fits E E I) : credit E I = 0 := by
  by_contra hn
  have hl := h.small (Nat.pos_of_ne_zero hn)
  obtain ⟨t,g,hg,he,rfl⟩ := h
  have hk := hb t g hg (he.trans Finset.inter_subset_left)
  omega

def score (E A : Family α) : ℕ := ∑ I ∈ A, credit E I

structure Layout (O E A : Family α) : Prop where
  fits : ∀ I ∈ A, Fits O E I
  disj : (A : Set (Finset α)).PairwiseDisjoint id

lemma Layout.empty (O E : Family α) : Layout O E ∅ := ⟨by simp,by simp⟩

lemma Fits.singleton (h : Fits O E I) : Layout O E {I} := by
  refine ⟨by simpa,?_⟩
  intro X hx Y hy hne
  exact False.elim (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm))

lemma Layout.sub (h : Layout O E A) : verts A ⊆ verts E := by
  intro x hx
  obtain ⟨I,hi,hx⟩ := mem_verts.mp hx
  exact (h.fits _ hi).sub hx

lemma Layout.mono (h : Layout O E A) (hs : F ⊆ A) : Layout O E F :=
  ⟨fun _ hi => h.fits _ (hs hi),fun _ hi _ hj => h.disj (hs hi) (hs hj)⟩

lemma Layout.lift (h : Layout O E A) (hs : E ∩ O ⊆ B ∩ G) : Layout G B A :=
  ⟨fun _ hi => (h.fits _ hi).mono hs,h.disj⟩

lemma Layout.hits (h : Layout O E A) (_h' : Layout O E A')
    (hd : Disjoint (verts A) (verts A')) : Disjoint A A' := by
  apply Finset.disjoint_left.mpr
  intro I hi hj
  obtain ⟨x,hx⟩ := (h.fits _ hi).nonempty
  exact Finset.disjoint_left.mp hd (subset_verts hi hx) (subset_verts hj hx)

lemma Layout.union (h : Layout O E A) (h' : Layout O E A')
    (hd : Disjoint (verts A) (verts A')) : Layout O E (A ∪ A') := by
  constructor
  · intro I hi
    rcases Finset.mem_union.mp hi with hi|hi
    · exact h.fits _ hi
    · exact h'.fits _ hi
  · intro I hi J hj hij
    rcases Finset.mem_union.mp hi with hi|hi <;>
      rcases Finset.mem_union.mp hj with hj|hj
    · exact h.disj hi hj hij
    · exact hd.mono (subset_verts hi) (subset_verts hj)
    · exact hd.symm.mono (subset_verts hi) (subset_verts hj)
    · exact h'.disj hi hj hij

def Chosen (O E A : Family α) : Prop :=
  Layout O E A ∧ (∀ I ∈ A, 0 < credit E I) ∧
    ∀ B, Layout O E B → score E B ≤ score E A

theorem exists_chosen (O E : Family α) : ∃ A, Chosen O E A := by
  classical
  let P := ((verts E).powerset.powerset).filter (Layout O E)
  have hm : ∀ B, B ∈ P ↔ Layout O E B := by
    intro B
    refine Finset.mem_filter.trans ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    exact Finset.mem_powerset.mpr (fun I hi => Finset.mem_powerset.mpr (h.fits I hi).sub)
  obtain ⟨B,hB,hmax⟩ := P.exists_max_image (score E) ⟨∅,(hm _).mpr (Layout.empty ..)⟩
  refine ⟨B.filter fun I => 0 < credit E I, ((hm _).mp hB).mono (Finset.filter_subset ..),
    fun _ hi => (Finset.mem_filter.mp hi).2, fun A hA => ?_⟩
  have hs : score E (B.filter (fun I => 0 < credit E I)) = score E B :=
    Finset.sum_filter_of_ne (fun _ _ h => Nat.pos_of_ne_zero h)
  exact (hmax _ ((hm _).mpr hA)).trans_eq hs.symm

noncomputable def layout (O E : Family α) : Family α := (exists_chosen O E).choose

noncomputable def L (O E : Family α) : ℕ := score E (layout O E)
noncomputable def excess (O E : Family α) : ℤ := 2 * pot O E - L O E

lemma chosen (O E : Family α) : Chosen O E (layout O E) := (exists_chosen O E).choose_spec

lemma Layout.le (h : Layout O E A) : score E A ≤ L O E := (chosen O E).2.2 _ h

lemma Fits.le (h : Fits O E I) : credit E I ≤ L O E := by
  simpa [score] using h.singleton.le

lemma Bare.zero (h : Bare E) : L E E = 0 := by
  unfold L score
  exact Finset.sum_eq_zero (fun I hi => h.credit_zero ((chosen E E).1.fits _ hi))

end Liu757

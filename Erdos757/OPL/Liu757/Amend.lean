module

public import OPL.Liu757.Mass

@[expose] public section

/-!
# A genuine replacement, and its reduced pieces
All labels on retained rows are checked. Transference only tests actual
scored interiors; it is not necessary to assume the whole ordinary part
survives after subsequent edge restoration.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


/-- The comparison graph M, with ordinary labels Q, after removing U. -/
structure Amend (O E Q M : Family α) (U : Finset α) : Prop where
  admiss : Admiss Q M
  smaller : measure M < measure E
  old : ∀ e ∈ del E U, e ∈ Q ↔ e ∈ O
  lift : ∀ I, Fits Q M I → Fits O E I ∧ Disjoint I U
  count : ∀ x, x ∉ U → deg M x ≤ deg E x

noncomputable def residual (E Q : Family α) (U : Finset α) (B : Family α) : ℤ :=
  norm E Q B (verts B \ U) - score E (layout Q B)

def newRows (E : Family α) (U : Finset α) (P : Collection α) : Family α :=
  total P \ del E U

def missingRows (E : Family α) (U : Finset α) (P : Collection α) : Family α :=
  del E U \ total P

def foreign (E : Family α) (U : Finset α) (P : Collection α) : Collection α :=
  P.filter (fun B => ¬ B ⊆ del E U)

def native (E : Family α) (U : Finset α) (P : Collection α) : Collection α :=
  P.filter (fun B => B ⊆ del E U)

lemma mem_foreign : B ∈ foreign E U P ↔ B ∈ P ∧ ¬ B ⊆ del E U := Finset.mem_filter
lemma mem_native : B ∈ native E U P ↔ B ∈ P ∧ B ⊆ del E U := Finset.mem_filter

lemma native_sub (E : Family α) (U : Finset α) (P : Collection α) :
    total (native E U P) ⊆ del E U := by
  intro e he
  obtain ⟨B,hb,hbe⟩ := mem_total.mp he
  exact (mem_native.mp hb).2 hbe

lemma native_inside (hs : del E U ⊂ E) (P : Collection α) : Inside E (native E U P) :=
  fun _ hb => Finset.ssubset_of_subset_of_ssubset (mem_native.mp hb).2 hs

lemma partition (E Q : Family α) (U : Finset α) (P : Collection α) :
    ∑ B ∈ foreign E U P, residual E Q U B +
      ∑ B ∈ native E U P, residual E Q U B =
        ∑ B ∈ P, residual E Q U B := by
  rw [add_comm]
  exact Finset.sum_filter_add_sum_filter_not .. 

lemma Packing.norm_sum (h : Packing P) (E Q : Family α) (U : Finset α) :
    norm E Q (total P) (verts (total P) \ U) =
      ∑ B ∈ P, norm E Q B (verts B \ U) := by
  induction P using Finset.induction_on with
  | empty => simp [norm,Liu757.pot,potOn,Liu757.bill,verts,pos]
  | @insert B P hb ih =>
    have hp := h.mono (Finset.subset_insert B P)
    have hd : Disjoint (verts B) (verts (total P)) := by
      rw [total_verts,Finset.disjoint_biUnion_right]
      intro C hc
      exact h.disj (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hc)
        (fun eq => hb (eq ▸ hc))
    rw [total_insert,verts_union,Finset.union_sdiff_distrib,
      norm_add Q E (h.piece _ (Finset.mem_insert_self ..)).clean hp.clean hd
        Finset.sdiff_subset Finset.sdiff_subset,ih hp,Finset.sum_insert hb]

lemma Packing.residual_sum (h : Packing P) (E Q : Family α) (U : Finset α) :
    (∑ B ∈ P, residual E Q U B) =
      norm E Q (total P) (verts (total P) \ U) - score E (merged Q P) := by
  simp only [residual,Finset.sum_sub_distrib,h.norm_sum,h.merged_score,Nat.cast_sum]

lemma Packing.residual_native (h : Packing P) (hr : total P ⊆ del E U) (Q : Family α) :
    (∑ B ∈ P, residual E Q U B) =
      norm E Q (total P) (verts (total P)) - score E (merged Q P) := by
  have hd := (verts_del_disjoint E U).mono_left (verts_mono hr)
  rw [h.residual_sum,Finset.sdiff_eq_self_of_disjoint hd]

lemma Amend.good (ha : Amend O E Q M U) (ch : Challenge O E) (hs : B ⊆ M) (hb : Piece B) :
    Good Q B := by
  have hk := ha.smaller
  have hn := Finset.card_le_card (verts_mono hs)
  have hm := Finset.card_le_card hs
  refine ch.ih Q B ?_ (ha.admiss.mono hs) hb
  unfold measure at *
  omega

lemma Amend.transfer (ha : Amend O E Q M U) (hs : B ⊆ M) :
    Transfer E Q B (verts B \ U) := by
  constructor
  · intro x hx
    refine Finset.mem_sdiff.mpr ⟨(chosen Q B).1.sub hx,?_⟩
    obtain ⟨I,hi,hxi⟩ := mem_verts.mp hx
    have hf := (chosen_scored hi).1.mono
      (Finset.inter_subset_inter hs (Finset.Subset.refl Q))
    exact Finset.disjoint_left.mp (ha.lift I hf).2 hxi
  · intro x hx
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans
      (ha.count x (Finset.mem_sdiff.mp hx).2)

lemma Amend.bound (ha : Amend O E Q M U) (ch : Challenge O E) (hs : B ⊆ M) (hb : Piece B) :
    residual E Q U B ≤ 4 := by
  have hk := (ha.good ch hs hb).norm (ha.transfer hs)
  unfold residual
  omega

lemma Amend.score (ha : Amend O E Q M U) (her : Reduces M P) (hA : Layout O E A)
    (hu : verts A ⊆ U) :
    Liu757.score E A + Liu757.score E (merged Q P) ≤ L O E := by
  have hl : Layout O E (merged Q P) := by
    constructor
    · intro I hi
      obtain ⟨B,hb,hI⟩ := Finset.mem_biUnion.mp hi
      exact (ha.lift _ ((chosen_scored hI).1.mono
        (Finset.inter_subset_inter ((sub_total hb).trans her.sub) (Finset.Subset.refl _)))).1
    · intro I hi J hj hne
      obtain ⟨B,hb,hi'⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨C,hc,hj'⟩ := Finset.mem_biUnion.mp hj
      by_cases he : B = C
      · subst C
        exact (chosen Q B).1.disj hi' hj' hne
      exact (her.disj hb hc he).mono (chosen_scored hi').1.sub (chosen_scored hj').1.sub
  have hd : Disjoint (verts A) (verts (merged Q P)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨I,hi,hxi⟩ := mem_verts.mp hy
    obtain ⟨B,hb,hI⟩ := Finset.mem_biUnion.mp hi
    have hxx := (ha.transfer ((sub_total hb).trans her.sub)).support (subset_verts hI hxi)
    exact (Finset.mem_sdiff.mp hxx).2 (hu hx)
  rw [←score_add _ (hA.hits hl hd)]
  exact (hA.union hl hd).le

end Liu757

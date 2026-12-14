module

public import OPL.Liu757.Removal

@[expose] public section

/-!
# A vertex-only form of the deletion ledger
Instead of separate link and incidence estimates for every configuration,
credit any specified family of rows lying wholly on the deleted points.
Every deleted edge contributes at most 1+3 to the upper bound and at
least 4 to twice the bill, so its leading contribution cancels.
This form simultaneously covers mixtures of intact and defective blocks.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E B F G A : Family α}
  {I J U V : Finset α} {P : Collection α} {x : α}

def buried (E : Family α) (U : Finset α) : Family α := E.filter (fun e => e ⊆ U)

lemma mem_buried {e : Finset α} : e ∈ buried E U ↔ e ∈ E ∧ e ⊆ U := Finset.mem_filter

lemma buried_mono (h : U ⊆ V) (E : Family α) : buried E U ⊆ buried E V := by
  intro e he
  exact mem_buried.mpr ⟨(mem_buried.mp he).1,(mem_buried.mp he).2.trans h⟩

lemma buried_inc (h : Clean E) (U : Finset α) : buried E U ⊆ Inc E U := by
  intro e he
  obtain ⟨he,hs⟩ := mem_buried.mp he
  obtain ⟨x,hx⟩ := h _ he
  exact mem_inc.mpr ⟨he,Finset.not_disjoint_iff.mpr ⟨x,hx,hs hx⟩⟩

lemma buried_disj (h : Clean E) (hd : Disjoint I J) :
    Disjoint (buried E I) (buried E J) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨he,hi⟩ := mem_buried.mp he
  obtain ⟨x,hx⟩ := h _ he
  exact Finset.disjoint_left.mp hd (hi hx) ((mem_buried.mp hf).2 hx)

lemma pin_links (h : Clean E) (U : Finset α) :
    (Inc (E \ del E U) (verts (del E U))).card + (buried E U).card ≤ (Inc E U).card := by
  rw [inc_del]
  have hs : Inc (Inc E U) (verts (del E U)) ⊆ Inc E U \ buried E U := by
    intro e he
    obtain ⟨he,hn⟩ := mem_inc.mp he
    exact Finset.mem_sdiff.mpr ⟨he,fun hb =>
      hn ((verts_del_disjoint E U).symm.mono_left (mem_buried.mp hb).2)⟩
  exact (Nat.add_le_add_right (Finset.card_le_card hs) _).trans_eq
    (Finset.card_sdiff_add_card_eq_card (buried_inc h _))

lemma pos_inc (E : Family α) (U : Finset α) : pos (Inc E U) U = pos E U := by
  ext p
  simp only [mem_pos,mem_inc]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨he,hu,hx⟩
    exact ⟨⟨he,Finset.not_disjoint_iff.mpr ⟨p.2,hx,hu⟩⟩,hu,hx⟩

lemma pin_pos (ha : Admiss O E) (U : Finset α) :
    (pos (E \ del E U) (verts (del E U))).card + (pos E U).card ≤ 3 * (Inc E U).card := by
  rw [inc_del,←pos_inc E U, ←Finset.card_union_of_disjoint
    (pos_vert_disj (verts_del_disjoint E U) _ _), ←pos_vertices]
  exact (ha.mono (Finset.filter_subset ..)).pos_bound _

lemma pin_delete (h : U ⊆ verts E) (hn : U.Nonempty) : del E U ⊂ E :=
  (Finset.ssubset_iff_of_subset (del_subset ..)).mpr (by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨e,he,hxe⟩ := mem_verts.mp (h hx)
    exact ⟨_,he,fun hk => Finset.disjoint_left.mp (mem_del.mp hk).2 hxe hx⟩)

lemma pot_del (O : Family α) (h : U ⊆ verts E) :
    pot O E + 2 * U.card + bill O (Inc E U) ≤
      pot O (del E U) + 9 * ((τ E : ℤ) - τ (del E U)) := by
  have he := pot_sub O (del_subset E U)
  rw [inc_del] at he
  have hsub : U ⊆ verts E \ verts (del E U) := fun _ hx =>
    Finset.mem_sdiff.mpr ⟨h hx,Finset.disjoint_right.mp (verts_del_disjoint E U) hx⟩
  have hk := Finset.card_le_card hsub
  omega

lemma pin_layout (ha : Layout O E A) (hs : verts A ⊆ U) :
    Disjoint (verts A) (verts (del E U)) := (verts_del_disjoint E U).symm.mono_left hs

/-- Exact bill version. The parameter f need only be a *lower* bound
on the number of buried edges. Hence f can be deliberately lowered
if there are no surviving links. -/
theorem Challenge.pin_fee (h : Challenge O E) (hu : U ⊆ verts E) (hn : U.Nonempty)
    (ha : Layout O E A) (hs : verts A ⊆ U) {f : ℕ} (hf : f ≤ (buried E U).card)
    (h2 : f + 2 ≤ (Inc E U).card) :
    excess O E + score E A + f + (pos E U).card + 4 * U.card + 2 +
      2 * bill O (Inc E U) ≤
      18 * ((τ E : ℤ) - τ (del E U)) + 4 * (Inc E U).card := by
  have hq := pin_links h.piece.clean U
  have hi := pin_pos h.admiss U
  have hd := h.delete (pin_delete hu hn) ha (pin_layout ha hs)
    (q := (Inc E U).card - f) (i := 3 * (Inc E U).card - (pos E U).card)
    (by omega) (by omega) (by omega)
  have hg := pot_del O hu
  omega

theorem Challenge.pin (h : Challenge O E) (hu : U ⊆ verts E) (hn : U.Nonempty)
    (ha : Layout O E A) (hs : verts A ⊆ U) {f : ℕ} (hf : f ≤ (buried E U).card)
    (h2 : f + 2 ≤ (Inc E U).card) :
    excess O E + score E A + f + (pos E U).card + 4 * U.card + 2 ≤
      18 * ((τ E : ℤ) - τ (del E U)) := by
  have hm := h.pin_fee hu hn ha hs hf h2
  have hb := bill_lower O (Inc E U)
  omega

lemma pos_singleton (E : Family α) (x : α) : (pos E {x}).card = deg E x := by
  rw [pos_right,Finset.sum_singleton]

lemma inc_singleton (E : Family α) (x : α) : (Inc E {x}).card = deg E x := by
  unfold Inc deg
  simp [Finset.disjoint_singleton_right]

lemma deg_pos (hx : x ∈ verts E) : 0 < deg E x := by
  obtain ⟨e,he,hxe⟩ := mem_verts.mp hx
  exact Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hxe⟩⟩

lemma del_del (E : Family α) (I J : Finset α) : del (del E I) J = del E (I ∪ J) := by
  ext e
  simp only [mem_del,Finset.disjoint_union_right,and_assoc]

lemma inc_mono (E : Family α) (h : I ⊆ J) : Inc E I ⊆ Inc E J := by
  intro e he
  obtain ⟨he,hn⟩ := mem_inc.mp he
  exact mem_inc.mpr ⟨he,fun hd => hn (hd.mono_right h)⟩

end Liu757

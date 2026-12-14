module

public import OPL.Liu757.Cost

@[expose] public section

/-!
# Incidence counts with multiplicities
Two links using the same vertex count as two positions.  Positions
are genuine (edge, point) pairs, so a later assignment can use each
one at most once.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E B F G : Family α} {I J V : Finset α}
  {P : Collection α} {e : Finset α} {p : Finset α × α}

def pos (E : Family α) (I : Finset α) : Finset (Finset α × α) :=
  (E ×ˢ I).filter (fun p => p.2 ∈ p.1)

lemma mem_pos : p ∈ pos E I ↔ p.1 ∈ E ∧ p.2 ∈ I ∧ p.2 ∈ p.1 := by
  simp only [pos,Finset.mem_filter,Finset.mem_product,and_assoc]

lemma pos_mono (h : F ⊆ E) (hk : I ⊆ J) : pos F I ⊆ pos E J := by
  intro p hp
  obtain ⟨hf,hi,hp⟩ := mem_pos.mp hp
  exact mem_pos.mpr ⟨h hf,hk hi,hp⟩

lemma pos_edges (E F : Family α) (I : Finset α) :
    pos (E ∪ F) I = pos E I ∪ pos F I := by
  ext p
  simp only [mem_pos, Finset.mem_union]
  tauto

lemma pos_vertices (E : Family α) (I J : Finset α) :
    pos E (I ∪ J) = pos E I ∪ pos E J := by
  ext p
  simp only [mem_pos,Finset.mem_union]
  tauto

lemma pos_edge_disj (h : Disjoint E F) (I J : Finset α) : Disjoint (pos E I) (pos F J) :=
  Finset.disjoint_left.mpr fun _ hp hq =>
    Finset.disjoint_left.mp h (mem_pos.mp hp).1 (mem_pos.mp hq).1

lemma pos_vert_disj (h : Disjoint I J) (E F : Family α) : Disjoint (pos E I) (pos F J) :=
  Finset.disjoint_left.mpr fun _ hp hq =>
    Finset.disjoint_left.mp h (mem_pos.mp hp).2.1 (mem_pos.mp hq).2.1

lemma pos_diff (hf : F ⊆ E) (I : Finset α) :
    (pos (E \ F) I).card + (pos F I).card = (pos E I).card := by
  rw [← Finset.card_union_of_disjoint (pos_edge_disj Finset.sdiff_disjoint _ _),
    ← pos_edges,Finset.sdiff_union_of_subset hf]

lemma pos_left (E : Family α) (I : Finset α) :
    (pos E I).card = ∑ e ∈ E, (e ∩ I).card := by
  let f : Finset α → Finset (Finset α × α) := fun e => {e} ×ˢ (e ∩ I)
  have heq : pos E I = E.biUnion f := by
    ext p
    simp only [mem_pos,f,Finset.mem_biUnion,Finset.mem_product,Finset.mem_singleton,
      Finset.mem_inter]
    constructor
    · rintro ⟨he,hx,hxe⟩
      exact ⟨p.1,he,rfl,hxe,hx⟩
    · rintro ⟨_,ha,hb,hc⟩
      subst_vars
      tauto
  have hd : (E : Set (Finset α)).PairwiseDisjoint f := by
    intro e _ s _ hne
    apply Finset.disjoint_left.mpr
    intro p he hs
    exact hne ((Finset.mem_singleton.mp (Finset.mem_product.mp he).1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp hs).1))
  rw [heq,Finset.card_biUnion hd]
  simp [f]

lemma pos_right (E : Family α) (I : Finset α) :
    (pos E I).card = ∑ x ∈ I, deg E x := by
  let f : α → Finset (Finset α × α) := fun x => (E.filter (fun e => x ∈ e)) ×ˢ {x}
  have heq : pos E I = I.biUnion f := by
    ext p
    simp only [mem_pos,f,Finset.mem_biUnion,Finset.mem_product,Finset.mem_singleton,
      Finset.mem_filter]
    constructor
    · rintro ⟨he,hx,hxe⟩
      exact ⟨p.2,hx,⟨he,hxe⟩,rfl⟩
    · rintro ⟨_,ha,hb,hc⟩
      subst_vars
      tauto
  have hd : (I : Set α).PairwiseDisjoint f := by
    intro x _ y _ hne
    apply Finset.disjoint_left.mpr
    intro p he hs
    exact hne ((Finset.mem_singleton.mp (Finset.mem_product.mp he).2).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp hs).2))
  rw [heq,Finset.card_biUnion hd]
  simp [f,deg]

lemma pos_sum {ι : Type*} {P : Finset ι} {f : ι → Finset α}
    (hd : (P : Set ι).PairwiseDisjoint f) (E : Family α) :
    ∑ B ∈ P, (pos E (f B)).card = (pos E (P.biUnion f)).card := by
  simp only [pos_right,Finset.sum_biUnion hd]

lemma pos_sum_le {ι : Type*} {P : Finset ι} {f : ι → Finset α}
    (hd : (P : Set ι).PairwiseDisjoint f) (E : Family α) (hs : ∀ B ∈ P, f B ⊆ V) :
    ∑ B ∈ P, (pos E (f B)).card ≤ (pos E V).card := by
  rw [pos_sum hd]
  exact Finset.card_le_card (pos_mono (Finset.Subset.refl _) (Finset.biUnion_subset.mpr hs))

lemma pos_bound (h : ∀ e ∈ E, (e ∩ I).card ≤ 3) : (pos E I).card ≤ 3 * E.card := by
  rw [pos_left]
  have hs := Finset.sum_le_sum h
  simpa [Nat.mul_comm] using hs

lemma Admiss.pos_bound (h : Admiss O E) (I : Finset α) : (pos E I).card ≤ 3 * E.card :=
  Liu757.pos_bound (fun e he => (Finset.card_le_card Finset.inter_subset_left).trans (h.size e he))

lemma inc_le_pos (E : Family α) (I : Finset α) : (Inc E I).card ≤ (pos E I).card := by
  have heq : (pos E I).image Prod.fst = Inc E I := by
    ext e
    constructor
    · intro he
      obtain ⟨⟨f,x⟩,hp,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hf,hx,hxf⟩ := mem_pos.mp hp
      exact mem_inc.mpr ⟨hf,Finset.not_disjoint_iff.mpr ⟨x,hxf,hx⟩⟩
    · intro he
      obtain ⟨hf,hd⟩ := mem_inc.mp he
      obtain ⟨x,hxe,hxI⟩ := Finset.not_disjoint_iff.mp hd
      exact Finset.mem_image.mpr ⟨(e,x),mem_pos.mpr ⟨hf,hxI,hxe⟩,rfl⟩
  rw [← heq]
  exact Finset.card_image_le

def ports (E B : Family α) := pos (E \ B) (verts B)

lemma Packing.ports_eq (h : Packing P) (hb : B ∈ P) (E : Family α) :
    ports E B = pos (E \ total P) (verts B) := by
  ext p
  simp only [ports,mem_pos,Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨he,hn⟩,hx,hxe⟩
    exact ⟨⟨he,fun ht => hn (by
      have h₁ := h.inherited (Finset.singleton_subset_iff.mpr hb) ht
        (show ¬ Disjoint p.1 (verts (total {B})) by
          rw [total_singleton]
          exact Finset.not_disjoint_iff.mpr ⟨p.2,hxe,hx⟩)
      rwa [total_singleton] at h₁)⟩,hx,hxe⟩
  · exact fun ⟨⟨he,hn⟩,hx,hxe⟩ => ⟨⟨he,fun hb' => hn (sub_total hb hb')⟩,hx,hxe⟩

theorem Packing.total_ports (h : Packing P) (E : Family α) :
    ∑ B ∈ P, (ports E B).card = (pos (E \ total P) (verts (total P))).card := by
  rw [total_verts, ← pos_sum h.disj]
  exact Finset.sum_congr rfl (fun B hb => by rw [h.ports_eq hb])

end Liu757

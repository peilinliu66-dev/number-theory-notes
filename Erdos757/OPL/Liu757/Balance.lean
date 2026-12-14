module

public import OPL.Liu757.Completions

@[expose] public section

/-!
# Incidence-normalized potential for replacements
Let a retained component expose a set V of old exterior vertices.
Its normalized potential is twice its value less the extra contacts
in the old piece. Transfer of layouts, Hall, and the case of a single
ordinary component are independent of the replacement being made.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O D E B F G A : Family α} {P : Collection α}
  {I J U V T R : Finset α} {x y z : α} {k m : ℕ}

noncomputable def norm (E O F : Family α) (V : Finset α) : ℤ :=
  2 * pot O F + (pos F V).card - (pos E V).card

lemma norm_side (O : Family α) (h : B ⊆ E) :
    norm E O B (verts B) = 2 * pot O B - (ports E B).card := by
  have hk := pos_diff h (verts B)
  unfold norm ports
  omega

lemma pos_change (h : ∀ x ∈ V, deg F x ≤ deg E x) :
    (pos F V).card ≤ (pos E V).card := by
  rw [pos_right,pos_right]
  exact Finset.sum_le_sum h

lemma layout_change (h : Layout O F A) (hs : verts A ⊆ V)
    (hd : ∀ x ∈ V, deg F x ≤ deg E x) :
    score F A + (pos F V).card ≤ score E A + (pos E V).card := by
  have hf : ∀ I ∈ A, credit F I + (pos F I).card ≤ credit E I + (pos E I).card := by
    intro I hi
    have h₁ := pos_change (F := F) (E := E) (V := I)
      (fun x hx => hd x (hs (subset_verts hi hx)))
    unfold credit
    omega
  have h₁ := Finset.sum_le_sum hf
  have hpos (B : Family α) : ∑ x ∈ A, (pos B x).card = (pos B (verts A)).card := pos_sum h.disj _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hpos, hpos] at h₁
  change score F A + (pos F (verts A)).card ≤ score E A + (pos E (verts A)).card at h₁
  have hk := pos_change (F := F) (E := E) (V := V \ verts A)
    (fun x hx => hd x (Finset.mem_sdiff.mp hx).1)
  have hs' (B : Family α) : (pos B (V \ verts A)).card + (pos B (verts A)).card =
      (pos B V).card := by
    rw [←Finset.card_union_of_disjoint (pos_vert_disj Finset.sdiff_disjoint _ _),
      ←pos_vertices, Finset.sdiff_union_of_subset hs]
  have hh := hs' F
  have hw := hs' E
  omega

structure Transfer (E O F : Family α) (V : Finset α) : Prop where
  support : verts (layout O F) ⊆ V
  degrees : ∀ x ∈ V, deg F x ≤ deg E x

lemma Good.norm (h : Good O F) (htr : Transfer E O F V) :
    Liu757.norm E O F V ≤ score E (layout O F) + (4 : ℤ) := by
  have hh := layout_change (chosen O F).1 htr.support htr.degrees
  unfold Liu757.norm
  have he : excess O F ≤ 4 := by
    rcases h.bound with h'|⟨hp,hl,_⟩
    · omega
    unfold excess
    omega
  unfold excess L at he
  omega

lemma Good.norm_eq (h : Good O F) (htr : Transfer E O F V)
    (he : Liu757.norm E O F V = score E (layout O F) + (4 : ℤ)) :
    PairCompatible F ∧ pot O F = 2 ∧ L O F = 0 ∧ (pos E V).card = (pos F V).card := by
  have hh := layout_change (chosen O F).1 htr.support htr.degrees
  unfold Liu757.norm at he
  rcases h.bound with h'|⟨hp,hl,hp'⟩
  · unfold excess L at h'
    omega
  have hd := pos_change htr.degrees
  exact ⟨hp',hp,hl,by omega⟩

lemma Packing.norm_charge (h : Packing P) (hi : Inside E P) (hd : Piece E)
    (hg : ∀ B ∈ P, Good O B) (hn : P.Nonempty) :
    norm E O (total P) (verts (total P)) + P.card + 1 ≤
      ((links E P).card : ℤ) + score E (merged O P) := by
  have hk := h.charge hi hd hg hn
  rw [norm_side O hi.sub]
  unfold ports
  omega

lemma norm_empty (E O : Family α) : norm E O ∅ (verts ∅) = 0 := by
  simp [norm,pot,potOn,bill,pos,verts]

lemma Good.norm_one (h : Good O B) (hs : B ⊂ E) (hd : Piece E) (hb : Piece B) :
    Liu757.norm E O B (verts B) ≤ score E (layout O B) + (2 : ℤ) := by
  rw [norm_side O hs.1]
  rcases h.bound with h'|⟨hp,hl,hp'⟩
  · have hh := idle_account hs.1 O
    unfold excess at h'
    omega
  · have hk := cap_lt_ports hs hd hb (hb.two hp' E)
    omega

lemma Good.norm_one_eq (h : Good O B) (hs : B ⊂ E) (hd : Piece E) (hb : Piece B)
    (hk : Liu757.norm E O B (verts B) = score E (layout O B) + (2 : ℤ)) :
    excess O B = 2 ∧ idle O E B = 0 ∧ 3 ≤ (ports E B).card := by
  rw [norm_side O hs.1] at hk
  rcases h.bound with h'|⟨hp,hl,hp'⟩
  · have hh := idle_account hs.1 O
    unfold excess at h'
    have hk' : excess O B = 2 := by unfold excess; omega
    have hu : idle O E B = 0 := by omega
    have hc := h.two_full hs.1 hu (show 0 ≤ excess O B by omega)
    exact ⟨hk',hu,cap_lt_ports hs hd hb (hc.cap hb)⟩
  · have hh := cap_lt_ports hs hd hb (hb.two hp' E)
    omega

lemma pos_add (F : Family α) (hd : Disjoint I J) :
    (pos F (I ∪ J)).card = (pos F I).card + (pos F J).card := by
  rw [pos_vertices,Finset.card_union_of_disjoint (pos_vert_disj hd _ _)]

lemma pos_add_edges (V : Finset α) (hd : Disjoint F G) :
    (pos (F ∪ G) V).card = (pos F V).card + (pos G V).card := by
  rw [pos_edges,Finset.card_union_of_disjoint (pos_edge_disj hd _ _)]

lemma pos_zero (h : Disjoint (verts E) V) : (pos E V).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨he,hx,hxe⟩ := mem_pos.mp hp
  exact Finset.disjoint_left.mp h (subset_verts he hxe) hx

lemma norm_add (O E : Family α) (hf : Clean F) (hg : Clean G)
    (hd : Disjoint (verts F) (verts G)) (hi : I ⊆ verts F) (hj : J ⊆ verts G) :
    norm E O (F ∪ G) (I ∪ J) = norm E O F I + norm E O G J := by
  have hh : Disjoint F G := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨x,hx⟩ := hf _ he
    exact Finset.disjoint_left.mp hd (subset_verts he hx) (subset_verts he' hx)
  unfold norm pot potOn
  rw [tau_add hf hg hd,verts_union,Finset.card_union_of_disjoint hd,bill_add _ hh,
    pos_add_edges _ hh,pos_add F (hd.mono hi hj),pos_add G (hd.mono hi hj),
    pos_add E (hd.mono hi hj),pos_zero (hd.mono_right hj),pos_zero (hd.symm.mono_right hi)]
  omega

end Liu757

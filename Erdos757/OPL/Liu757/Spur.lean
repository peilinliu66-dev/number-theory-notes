module

public import OPL.Liu757.Fan

@[expose] public section

/-!
# Saving the entire contraction argument on a spur by the sharp price
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


lemma Crest.ports_mono (h : Crest O E) (hb : B ⊆ M) (hm : M ⊆ E)
    (add : (verts M).card + B.card ≤ (verts B).card + M.card) :
    (ports E M).card ≤ (ports E B).card := by
  have hp := pos_diff (hb.trans hm) (verts B)
  have hp' := pos_diff hm (verts M)
  rw [regular_size (E:=B) (fun e he => h.size (hm (hb he)))] at hp
  rw [regular_size (E:=M) (fun e he => h.size (hm he))] at hp'
  have hi := Finset.card_sdiff_add_card_eq_card (verts_mono hb)
  have hv := pos_add E (Finset.sdiff_disjoint (s:=verts B) (t:=verts M))
  rw [Finset.sdiff_union_of_subset (verts_mono hb)] at hv
  have hd : (pos E (verts M \ verts B)).card ≤ (verts M \ verts B).card * 3 := by
    rw [pos_right]
    apply le_trans (Finset.sum_le_sum (g:=fun _ => 3) (fun x hx => ?_))
    · simp
    have := h.degrees (verts_mono hm (Finset.mem_sdiff.mp hx).1)
    omega
  unfold ports
  omega

lemma ports_cost (hs : D ⊆ M) (hh : M ⊆ E) (ha : Admiss O E) :
    (ports E D).card ≤ (ports E M).card + 3 * (M \ D).card := by
  have hd : E \ D ⊆ (E \ M) ∪ (M \ D) := by
    intro e he
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
    by_cases he' : e ∈ M
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he',hn⟩)
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,he'⟩)
  have ht := Finset.card_le_card (pos_mono hd (verts_mono hs))
  rw [pos_edges] at ht
  exact (ht.trans (Finset.card_union_le ..)).trans
    (Nat.add_le_add_left ((ha.mono (Finset.sdiff_subset.trans hh)).pos_bound _) _)

lemma Packing.excluded (h : Packing P) (ha : A ∈ P) :
    Disjoint (verts A) (verts (total (P.erase A))) := by
  rw [total_verts,Finset.disjoint_biUnion_right]
  exact fun B hb => h.disj ha (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1.symm

lemma Reduces.remote_count (hr : Reduces M P) (hb : Piece B) (hm : B ⊆ M)
    (hf : A ∈ P) (ha : ¬Disjoint (verts A) (verts B))
    (hn : ∀ g ∈ M, g ∉ B → ¬ Disjoint g (verts A)) :
    (P.erase A).card ≤ (M \ total P).card := by
  have hd := hr.toPacking.excluded hf
  have hp := hr.toPacking.mono (Finset.erase_subset A P)
  have ht : total (P.erase A) ⊆ B := by
    intro e he
    have he' := hr.sub (total_mono (Finset.erase_subset A P) he)
    by_contra hne
    exact hn e he' hne (hd.symm.mono_left (subset_verts he))
  have hi : Inside B (P.erase A) := by
    intro K hk
    have hh := (sub_total hk).trans ht
    refine ⟨hh,?_⟩
    intro h'
    exact ha (hd.mono_right (verts_mono (h'.trans (sub_total hk))))
  rcases (P.erase A).eq_empty_or_nonempty with he|he
  · simp [he]
  apply ((hp.count_lt hi hb he).le.trans (Finset.card_le_card ?_))
  intro g hg
  obtain ⟨hg,hgn,hg'⟩ := mem_links.mp hg
  refine Finset.mem_sdiff.mpr ⟨hm hg,?_⟩
  intro ht'
  exact hgn (hr.toPacking.inherited (Finset.erase_subset ..) ht' hg')

lemma Sharp.spur (h : Sharp O E) (hc : Challenge O E)
    (hs : M ⊂ E) (hr : Reduces M P) (hm : 2 ≤ pot O M) (ht : (ports E M).card ≤ 4)
    (hb : Piece B) (hi : B ⊆ M) (hf : A ∈ P) (ha : ¬Disjoint (verts A) (verts B))
    (hn : ∀ g ∈ M, g ∉ B → ¬ Disjoint g (verts A)) (h1 : ¬TwoPorts E A) : False := by
  have hp := reduces_inside hr hs
  have hh := h.total_price hr.toPacking hp
    (fun B hb => hc.sub (hp B hb) (hr.piece B hb))
  have hd := hr.remote_count hb hi hf ha hn
  have ht' := ports_cost hr.sub hs.1 hc.admiss
  have hb' := pot_reduction O hr.sub hr.same
  have hc' := bill_lower O (M \ total P)
  have hq : assignments E P ≤ 2 * (P.erase A).card + 1 := by
    have ha' := Finset.sum_erase_add _ (seats E) hf
    rw [show seats E A = 1 by simp [seats,h1]] at ha'
    have hu := Finset.sum_le_sum (g:=fun _ => 2) (s:=P.erase A)
      (fun C hC => (seats_spec (hr.piece C (Finset.mem_erase.mp hC).2) E).2.1)
    rw [Finset.sum_const,smul_eq_mul] at hu
    unfold assignments
    omega
  omega

end Liu757

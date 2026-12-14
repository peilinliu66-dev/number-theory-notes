module

public import OPL.Liu757.LeafArms

@[expose] public section

/-!
# Pair compatibility of the double frame without enumerating placements
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a b : Frame α} {u v i l : α}


lemma paired_cross (he : E = a.rows ∪ b.rows) (hh : τ E = 6)
    (hu : u ∈ a.int) (hv : v ∈ b.int) : Compatible E u v := by
  obtain ⟨T,_,hc,hx,ht⟩ := a.one hu
  obtain ⟨U,_,hd,hy,hs⟩ := b.one hv
  have hk : IsTransversal E (T ∪ U) := he.symm ▸ ht.union hs
  exact ⟨_,optimal hk ((Finset.card_union_le ..).trans (by omega)),
    Finset.mem_union_left _ hx,Finset.mem_union_right _ hy⟩

lemma paired_same (he : E = a.rows ∪ b.rows) (hh : τ E = 6) (hs : a.ext ⊆ b.int)
    (hu : u ∈ a.int) (hv : v ∈ a.int) : Compatible E u v := by
  obtain ⟨i,hi,T,_,hc,ht,hx,hy⟩ := a.prescribed_pair hu hv
  obtain ⟨U,_,hd,hk,hs⟩ := b.one (hs hi)
  have hh' : IsTransversal E (T ∪ U) := by
    rw [he]
    exact join_covers (enlarge ht (Finset.insert_subset (Finset.mem_union_right _ hk)
      Finset.subset_union_left)) (enlarge hs Finset.subset_union_right)
  exact ⟨_,optimal hh' ((Finset.card_union_le ..).trans (by omega)),
    Finset.mem_union_left _ hx,Finset.mem_union_left _ hy⟩

namespace Far

variable (h : Far O E a b e f x y z)
include h

lemma people : verts E = a.int ∪ b.int := by
  refine Finset.Subset.antisymm ?_ (Finset.union_subset h.ha.inside h.lifted.inside)
  intro u hu
  obtain ⟨g,hg,hug⟩ := mem_verts.mp hu
  rw [h.joined] at hg
  rcases Finset.mem_union.mp hg with hg|hg
  · exact Finset.union_subset Finset.subset_union_left
      (h.reaches.trans Finset.subset_union_right) (Frame.labels hg hug)
  exact Finset.union_subset Finset.subset_union_right
    (h.reverse.trans Finset.subset_union_left) (Frame.labels hg hug)

lemma all_pairs : PairCompatible E := by
  have he := h.joined
  have hf := he.trans (Finset.union_comm ..)
  intro u hu v hv
  rw [h.people] at hu hv
  rcases Finset.mem_union.mp hu with hu|hu <;> rcases Finset.mem_union.mp hv with hv|hv
  · exact paired_same he h.six h.reaches hu hv
  · exact paired_cross he h.six hu hv
  · exact paired_cross hf h.six hu hv
  exact paired_same hf h.six h.reverse hu hv

lemma exception : (verts E).card = 14 ∧ E.card = 12 ∧ E ⊆ O ∧ τ E = 6 ∧
    pot O E = 2 ∧ PairCompatible E := by
  refine ⟨?_,?_,?_,h.six,h.whole.2.1,h.all_pairs⟩
  · rw [h.people,Finset.card_union_of_disjoint h.apart.symm,a.seven,b.seven]
  · rw [h.joined,Finset.card_union_of_disjoint (Frame.rows_disj h.apart.symm),a.six,b.six]
  rw [h.joined]
  exact Finset.union_subset (h.ha.trans Finset.inter_subset_right)
    (h.lifted.trans Finset.inter_subset_right)

lemma good : Good O E :=
  Good.silent h.risk.zero (Or.inr ⟨h.whole.2.1,h.risk.zero,h.all_pairs⟩)

end Far

structure Failure (O E : Family α) : Prop extends Risk O E where
  bad : ¬Good O E

lemma Challenge.failure (h : Challenge O E) (hn : ¬Good O E) : Failure O E :=
  ⟨h.risk hn,hn⟩

lemma Failure.strict (h : Failure O E) (hf : Fits O E I) :
    19 ≤ (pos E I).card := by
  by_contra! hlo
  obtain ⟨a,ha,rfl⟩ := hf.frame
  obtain ⟨e,f,x,y,hh⟩ := h.toRisk.cross ha (by omega)
  obtain ⟨z,hz⟩ := hh.leaf
  obtain ⟨b,hb⟩ := hz.far
  exact h.bad hb.good

end Liu757

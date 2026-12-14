module

public import OPL.Liu757.Dart

@[expose] public section

/-!
# The exact one-position refund at a newly marked triple
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dart

variable (h : Dart O E e x y z f g T)
include h


lemma outside (V : Finset α) (hd : Disjoint V e) :
    (pos E V).card ≤ (pos (del E e ∪ {T}) V).card + 1 := by
  apply adjoint_price h.alt _ V hd
  intro W hw
  refine price_all (j:=3) (I:=T) ?_ (h.away.mono_right h.sub).symm ?_
    (fun u _ => h.debit u) hw
  · intro I hi
    have hf : f ∩ I ⊆ f.erase y := fun u hu => Finset.mem_erase.mpr
      ⟨by rintro rfl;exact Finset.disjoint_left.mp hi (Finset.mem_inter.mp hu).2 h.root,
        (Finset.mem_inter.mp hu).1⟩
    have hg : g ∩ I ⊆ g.erase z := fun u hu => Finset.mem_erase.mpr
      ⟨by rintro rfl;exact Finset.disjoint_left.mp hi (Finset.mem_inter.mp hu).2 h.flip.root,
        (Finset.mem_inter.mp hu).1⟩
    rw [h.inc,pos_left,Finset.sum_insert (by simp [h.left.apart.symm,h.right.apart.symm]),
      Finset.sum_insert (by simpa using h.fg),Finset.sum_singleton,
      Finset.disjoint_iff_inter_eq_empty.mp hi.symm,Finset.card_empty]
    have := (Finset.card_le_card hf).trans_eq h.left.two
    have := (Finset.card_le_card hg).trans_eq h.right.two
    omega
  rw [pos_left,Finset.sum_singleton,Finset.inter_self,h.triple]

lemma ledger (hr : Reduces (del E e ∪ {T}) P) :
    Rewired O E (O ∩ del E e) (del E e ∪ {T}) e P 1 := by
  have ht : T ∈ total P := hr.need h.admiss.clean (by
    rw [h.plus,Finset.union_comm,Finset.singleton_union,Finset.erase_insert h.fresh]
    omega)
  have hn := hr.new_eq rfl h.alt.symm (Finset.singleton_subset_iff.mpr ht)
  refine ⟨h.fail.piece,h.fail.zero,h.amendment,
    pin_delete (subset_verts h.cut.edge) ⟨_,h.root⟩,hr,
    fun B hb => h.amendment.good h.fail.toChallenge ((sub_total hb).trans hr.sub)
      (hr.piece _ hb),by rw [hn],hr.special hn ?_,h.outside⟩
  intro I hi W hw
  rw [Finset.mem_singleton.mp hi,Finset.mem_singleton.mp hw]
  obtain ⟨u,hu⟩ := h.ne
  exact Finset.not_disjoint_iff.mpr ⟨_,hu,hu⟩

lemma stitched : Piece (del E e ∪ {T}) ∧ PairCompatible (del E e ∪ {T}) ∧
    L (O ∩ del E e) (del E e ∪ {T}) = 0 := by
  obtain ⟨P,hp⟩ := h.admiss.clean.reduce
  obtain ⟨h₁,h₂,h₃,_⟩ := (h.ledger hp).repay le_rfl h.price.ge
    (h.joined.extend Finset.subset_union_left h.admiss.clean h.vtx.le) h.space
  exact ⟨h₁,h₂,h₃⟩

lemma large : 1 < (del E e ∪ {T}).card := by
  obtain ⟨u,hu⟩ := h.ne
  obtain ⟨I,hi,_⟩ := mem_verts.mp (h.supp hu)
  have := Finset.card_pos.mpr (show (del E e).Nonempty from ⟨_,hi⟩)
  rw [Finset.card_union_of_disjoint h.alt,Finset.card_singleton]
  omega

lemma risk : Risk (O ∩ del E e) (del E e ∪ {T}) :=
  ⟨h.fail.under h.amendment.smaller h.admiss h.stitched.1 h.large,h.stitched.2.2,h.price.ge⟩

end Dart

lemma Risk.strict_marked (h : Risk O E) (he : e ∈ E) (hn : e ∉ O) : Sharp O E := by
  refine ⟨h.piece,?_⟩
  intro I hi
  by_contra! hc
  obtain ⟨a,ha,rfl⟩ := hi.frame
  obtain ⟨e,f,x,y,hh⟩ := h.cross ha (by omega)
  obtain ⟨z,hz⟩ := hh.leaf
  obtain ⟨b,hb⟩ := hz.far
  exact hn (hb.exception.2.2.1 he)

lemma Dart.strict (h : Dart O E e x y z f g T) :
    Sharp (O ∩ del E e) (del E e ∪ {T}) :=
  h.risk.strict_marked (by simp) h.red

end Liu757

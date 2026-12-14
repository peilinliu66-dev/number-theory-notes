module

public import OPL.Liu757.SharpBill

@[expose] public section

/-!
# Incompatible points of a minimum failure; no two non-leaves can conflict
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


lemma removed_ledger (hu : U ⊆ verts E) (hr : Reduces (del E U) P) :
    U ⊆ verts E \ verts (total P) ∧
    Inc E U ⊆ E \ total P ∧ (E \ total P).card =
      (Inc E U).card + (del E U \ total P).card := by
  have hdis := (verts_del_disjoint E U).mono_left (verts_mono hr.sub)
  refine ⟨fun _ hx => Finset.mem_sdiff.mpr ⟨hu hx,Finset.disjoint_right.mp hdis hx⟩,?_,?_⟩
  · intro g hg
    obtain ⟨hg,hn⟩ := mem_inc.mp hg
    exact Finset.mem_sdiff.mpr ⟨hg,fun hi => hn (mem_del.mp (hr.sub hi)).2⟩
  have := Finset.card_sdiff_add_card_eq_card hr.sub
  have := Finset.card_sdiff_add_card_eq_card (hr.sub.trans (del_subset E U))
  have := inc_card_add_del E U
  omega

lemma of_drop (hc : Clean E)
    (ht : τ (del E U) + U.card ≤ τ E) : Ask E U := by
  obtain ⟨T,hT⟩ := (hc.mono (del_subset E U)).opt
  exact ⟨T ∪ U,optimal hT.1.of_del ((Finset.card_union_le ..).trans
    (by rw [hT.2]; exact ht)),Finset.subset_union_right⟩

lemma inc_pair (hxy : x ≠ y) (hl : IsL3 (Inc E {x,y})) (d₁ : 2 ≤ deg E x)
    (d₂ : 2 ≤ deg E y) : 3 ≤ (Inc E {x,y}).card := by
  by_contra! hlo
  have h₁ : Inc E {x} = Inc E {x,y} :=
    Finset.eq_of_subset_of_card_le (inc_mono E (by simp)) (by rw [inc_singleton];omega)
  have h₂ : Inc E {y} = Inc E {x,y} :=
    Finset.eq_of_subset_of_card_le (inc_mono E (by simp)) (by rw [inc_singleton];omega)
  have hall {e : Finset α} (he : e ∈ Inc E {x,y}) : ({x,y} : Finset α) ⊆ e := by
    have hx := (mem_inc.mp (h₁.symm ▸ he : e ∈ Inc E {x})).2
    have hy := (mem_inc.mp (h₂.symm ▸ he : e ∈ Inc E {y})).2
    simp_all only [Finset.disjoint_singleton_right,not_not,Finset.insert_subset_iff,
      Finset.singleton_subset_iff,and_self]
  obtain ⟨e,he,f,hf,hne⟩ := Finset.one_lt_card.mp (show 1 < (Inc E {x,y}).card by
    rw [←h₁,inc_singleton];omega)
  have hh := (Finset.card_le_card (Finset.subset_inter (hall he) (hall hf))).trans
    (hl.linear _ he _ hf hne)
  rw [Finset.card_pair hxy] at hh
  omega

namespace Failure

variable (h : Failure O E)
include h

lemma compatible (hx : x ∈ verts E) (hy : y ∈ verts E)
    (dx : 2 ≤ deg E x) (dy : 2 ≤ deg E y) : Compatible E x y := by
  have hx' := h.piece.crit.available h.piece.clean hx
  by_cases hxy : x = y
  · subst y;exact hx'.same
  by_contra hn
  have hu : ({x,y} : Finset α) ⊆ verts E :=
    Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  have hi := pin_delete hu (Finset.insert_nonempty ..)
  obtain ⟨P,hr⟩ := (h.piece.clean.mono hi.1).reduce
  have hd : τ E < τ (del E {x,y}) + ({x,y} : Finset α).card :=
    lt_of_not_ge (fun ht => hn (ask_pair.mp (of_drop h.piece.clean ht)))
  obtain ⟨h₁,h₂,h₃⟩ := removed_ledger hu hr
  have hj := Finset.card_le_card h₁
  have hk := Finset.card_le_card (inc_mono E
    (show ({x} : Finset α) ⊆ {x,y} by simp))
  rw [inc_singleton] at hk
  have hm := reduces_inside hr hi
  have hs := h.sharp.price hr.toPacking hm
    (fun B hb => h.toChallenge.sub (hm B hb) (hr.piece B hb))
    (Finset.card_pos.mp (by omega))
    ((verts_del_disjoint E {x,y}).mono_left (verts_mono hr.sub)).symm
  have hp' : (pos E {x,y}).card = deg E x + deg E y := by
    rw [←Finset.singleton_union,pos_add _
      (Finset.disjoint_singleton_left.mpr (by simp [hxy])),pos_singleton,pos_singleton]
  rw [hr.same,hp'] at hs
  rw [Finset.card_pair hxy] at hd hj
  have he : ∀ e ∈ E \ total P, e.card ≤ 3 :=
    fun _ he => h.admiss.size _ (Finset.mem_sdiff.mp he).1
  have hl := loss_zero he O
  have hc := h.cost
  have ho := loss_ordinary (O:=O) he (by omega)
  have hw := inc_pair hxy (h.admiss.ordinary.l3.mono (Finset.subset_inter
    (Finset.filter_subset ..) (h₂.trans ho))) dx dy
  omega

lemma leaf (hp : pot O E = 2) : ∃ x ∈ verts E, deg E x = 1 := by
  by_contra! hh
  have h₂ : ∀ x ∈ verts E, 2 ≤ deg E x := by
    intro x hx
    have := deg_pos hx
    have := hh x hx
    omega
  exact h.bad (Good.silent h.zero (Or.inr ⟨hp,h.zero,
    fun x hx y hy => h.compatible hx hy (h₂ _ hx) (h₂ _ hy)⟩))

end Failure

end Liu757

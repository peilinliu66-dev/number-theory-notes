module

public import OPL.Liu757.Patch

@[expose] public section

/-!
# Exterior demands: a uniform proof for singletons and pairs
If an extra row has a unique contact with the deleted interiors,
its remaining vertices are individually hittable, even if the row
is a pair. The higher premium of the old pair pays the new singleton.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


def Can (E N : Family α) : Prop := ∃ T, Minimum E T ∧ IsTransversal N T

lemma Can.mono (h : Can E N) (hf : F ⊆ N) : Can E F := by
  obtain ⟨T,ht,hN⟩ := h
  exact ⟨T,ht,hN.mono hf⟩

lemma can_empty (h : Clean E) : Can E ∅ := by
  obtain ⟨T,ht⟩ := h.opt
  exact ⟨_,ht,by simp [IsTransversal]⟩

lemma can_single : Can E {e} ↔ ∃ T, Minimum E T ∧ (e ∩ T).Nonempty := by
  simp [Can,IsTransversal]

lemma can_both : Can E {e,f} ↔ ∃ T, Minimum E T ∧
    (e ∩ T).Nonempty ∧ (f ∩ T).Nonempty := by simp [Can,IsTransversal]

lemma not_can (h : Clean (E ∪ N)) (hn : ¬Can E N) : τ E < τ (E ∪ N) := by
  by_contra! hh
  obtain ⟨T,ht⟩ := h.opt
  exact hn ⟨_,optimal (ht.1.mono Finset.subset_union_left) (ht.2.le.trans hh),
    ht.1.mono Finset.subset_union_right⟩

lemma Reduces.must_use (hr : Reduces (E ∪ N) P) (hclean : Clean (E ∪ N)) (hn : ¬Can E N)
    (he : ∀ e ∈ N, Can E (N.erase e)) : N ⊆ total P := by
  have ht : ∀ T, Minimum E T → IsTransversal (total P) T → False := by
    intro T hm hh
    have hk := (tau_le hh).trans_eq hm.2
    rw [hr.same] at hk
    exact (not_can hclean hn).not_ge hk
  intro e he'
  by_contra hnot
  obtain ⟨T,hm,hn⟩ := he _ he'
  apply ht T hm
  intro f hf
  rcases Finset.mem_union.mp (hr.sub hf) with ha|ha
  · exact hm.1 _ ha
  exact hn _ (Finset.mem_erase.mpr ⟨fun eq => hnot (eq ▸ hf),ha⟩)

structure Front (E : Family α) (U e : Finset α) (x : α) : Prop where
  live : e ∈ E
  one : e ∩ U = {x}

lemma Front.both (h : Front E U e x) : x ∈ e ∧ x ∈ U :=
  Finset.mem_inter.mp (show x ∈ e ∩ U by rw [h.one]; simp)

lemma Front.inc (h : Front E U e x) : e ∈ Inc E U :=
  mem_inc.mpr ⟨h.live,Finset.not_disjoint_iff.mpr ⟨x,h.both⟩⟩

lemma Front.sizes (h : Front E U e x) (hc : Challenge O E) :
    (e \ U).card + 1 = e.card ∧ 1 ≤ (e \ U).card ∧ (e \ U).card ≤ 2 := by
  have hk := Finset.card_sdiff_add_card_inter e U
  rw [h.one, Finset.card_singleton] at hk
  have hs := hc.big h.live
  have hb := hc.admiss.size e h.live
  omega

lemma bonus_one (O : Family α) (he : e ∈ E) : prem O e ≤ bonus O E := by
  simpa [bonus] using bonus_mono O (Finset.singleton_subset_iff.mpr he)

lemma Front.rate (h : Front E U e x) (hc : Challenge O E) (Q : Family α) :
    toll Q {e \ U} U ≤ 6 + (bonus O (Inc E U) : ℤ) := by
  have hp := bonus_one O h.inc
  obtain ⟨h₁,h₂,h₃⟩ := h.sizes hc
  rw [toll_single,Finset.sdiff_eq_self_of_disjoint Finset.sdiff_disjoint]
  unfold prem at hp
  rcases Nat.eq_or_lt_of_le h₂ with hf|hf
  · rw [fee_singleton _ hf.symm]
    rw [fee_pair _ (show e.card = 2 by omega)] at hp
    omega
  rw [fee_pair _ (show (e \ U).card = 2 by omega)]
  omega

lemma Front.patch (h : Front E U e x) (hc : Challenge O E) (hU : U ⊆ verts E)
    (hg : 2 ≤ (Inc E U).card) (hnot : ¬Can (del E U) {e \ U}) :
    Amend O E (patchLabel O E U e) (del E U ∪ {e \ U}) U ∧
    (verts (del E U ∪ {e \ U})).card + U.card ≤ (verts E).card + 0 ∧
    Disjoint ({e \ U} : Family α) (del E U) := by
  have hd : Disjoint ({e \ U} : Family α) (del E U) := by
    apply Finset.disjoint_singleton_left.mpr
    intro hex
    obtain ⟨T,ht⟩ := (hc.piece.clean.mono (del_subset E U)).opt
    exact hnot (can_single.mpr ⟨T,ht,ht.1 _ hex⟩)
  have hw : (verts (del E U ∪ {e \ U})).card + U.card ≤ (verts E).card + 0 := by
    rw [←Finset.card_empty (α:=α)]
    apply patch_size hU
    simp [verts]
    exact (subset_verts h.live).trans Finset.subset_union_right
  refine ⟨hc.admiss.patch h.live ?_ ?_ hd ?_ (by omega) ?_, hw,hd⟩
  · intro f hf
    rw [Finset.mem_singleton.mp hf]
    exact Finset.card_pos.mp (h.sizes hc).2.1
  · intro f hf
    rw [Finset.mem_singleton.mp hf]
    exact le_trans (h.sizes hc).2.2 (by decide)
  · simpa
  · intro z hz
    apply le_trans _ (deg_subset (Finset.singleton_subset_iff.mpr h.inc) z)
    simp [deg_single,hz]

theorem Challenge.exterior (h : Challenge O E) (h0 : 0 ≤ excess O E)
    (ha : Flock O E A) (hn : A.Nonempty) (hk : A.card ≤ 2)
    (he : Front E (verts A) e x) :
    Can (del E (verts A)) {e \ verts A} := by
  by_contra hh
  have hg := ha.ge h.admiss hn
  obtain ⟨ha',hw,hd⟩ := he.patch h ha.sub (by omega) hh
  obtain ⟨P,hp⟩ := ha'.admiss.clean.reduce
  have hnew := hp.new_eq rfl hd (hp.must_use ha'.admiss.clean hh
    (by simp [can_empty (h.piece.clean.mono (del_subset E (verts A)))]))
  have hc := hp.special hnew (by
    intro f hf g hg'
    rw [Finset.mem_singleton.mp hf,Finset.mem_singleton.mp hg']
    exact Finset.not_disjoint_iff.mpr (by
      obtain ⟨z,hz⟩ := Finset.card_pos.mp (he.sizes h).2.1
      exact ⟨z,hz,hz⟩))
  have hq := ha'.quick h hp ha hn hw
  rw [hnew] at hq
  have ht := not_can ha'.admiss.clean hh
  have hrate := he.rate h (patchLabel O E (verts A) e)
  omega

end Liu757

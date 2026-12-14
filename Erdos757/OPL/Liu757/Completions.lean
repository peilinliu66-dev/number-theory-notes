module

public import OPL.Liu757.Flock

@[expose] public section

/-!
# Combining local completions and all requests on one or two intact blocks
This file proves the intact-block part of Liu §3 uniformly for any
number of further rows in the surrounding piece.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E B F G A : Family α}
  {I J U V T R : Finset α} {x y z : α} {k m : ℕ}

/-- With R already selected, pay at most k new points to meet F
and simultaneously request the points in U. -/
def Pay (F : Family α) (R U : Finset α) (k : ℕ) : Prop :=
  ∃ T : Finset α, T.card ≤ k ∧ IsTransversal F (T ∪ R) ∧ U ⊆ T ∪ R

theorem Pay.intro (ht : IsTransversal F T) (hc : T.card ≤ k) (hs : U ⊆ T) (R : Finset α) :
    Pay F R U k :=
  ⟨T,hc,enlarge ht Finset.subset_union_left,hs.trans Finset.subset_union_left⟩

lemma Pay.mono (h : Pay F R U k) (hf : B ⊆ F) (hu : V ⊆ U ∪ R) : Pay B R V k := by
  obtain ⟨T,ht,hcov,hs⟩ := h
  exact ⟨_,ht,hcov.mono hf,hu.trans (Finset.union_subset hs Finset.subset_union_right)⟩

lemma Pay.union (h : Pay F R U k) (h' : Pay G R V m) : Pay (F ∪ G) R (U ∪ V) (k + m) := by
  obtain ⟨T,ht,hcov,hs⟩ := h
  obtain ⟨W,hw,hcw,hs'⟩ := h'
  have ht' : T ∪ R ⊆ T ∪ W ∪ R := Finset.union_subset_union Finset.subset_union_left
    (Finset.Subset.refl _)
  have hw' : W ∪ R ⊆ T ∪ W ∪ R := Finset.union_subset_union Finset.subset_union_right
    (Finset.Subset.refl _)
  exact ⟨_,(Finset.card_union_le ..).trans (Nat.add_le_add ht hw),
    join_covers (enlarge hcov ht') (enlarge hcw hw'),
    Finset.union_subset (hs.trans ht') (hs'.trans hw')⟩

lemma Pay.add_edge (h : Pay F R U k) {e : Finset α} (he : (e ∩ (U ∪ R)).Nonempty) :
    Pay (insert e F) R U k := by
  obtain ⟨T,ht,hcov,hs⟩ := h
  obtain ⟨x,hx⟩ := he
  obtain ⟨hxe,hxs⟩ := Finset.mem_inter.mp hx
  refine ⟨_,ht,?_,hs⟩
  intro f hf
  rcases Finset.mem_insert.mp hf with rfl|hf
  · exact ⟨x,Finset.mem_inter.mpr ⟨hxe,Finset.union_subset hs Finset.subset_union_right hxs⟩⟩
  exact hcov _ hf

lemma Pay.finish (h : Pay (Inc E I) R U k) (hr : Minimum (del E I) R)
    (hk : τ E = τ (del E I) + k) : Ask E U := by
  obtain ⟨T,ht,hcov,hs⟩ := h
  have hcov' := join_covers (enlarge hr.1 (Finset.subset_union_right (s₁ := T))) hcov
  rw [combine] at hcov'
  refine ⟨_,optimal hcov' ?_,hs⟩
  apply le_trans (Finset.card_union_le ..)
  rw [hr.2,hk,Nat.add_comm]
  exact Nat.add_le_add_left ht _

lemma Pay.cost (h : Pay (Inc E I) R U k) (hr : Minimum (del E I) R) :
    τ E ≤ τ (del E I) + k := by
  obtain ⟨T,ht,hcov,_⟩ := h
  have hcov' := join_covers (enlarge hr.1 (Finset.subset_union_right (s₁ := T))) hcov
  rw [combine] at hcov'
  apply le_trans ((tau_le hcov').trans (Finset.card_union_le ..))
  rw [hr.2,Nat.add_comm]
  exact Nat.add_le_add_left ht _

lemma inc_union (E : Family α) (I J : Finset α) : Inc E (I ∪ J) = Inc E I ∪ Inc E J := by
  ext e
  simp only [mem_inc, Finset.disjoint_union_right,Finset.mem_union]
  tauto

lemma Pay.adjoin (h : Pay (Inc E I) R U k) (h' : Pay (Inc E J) R V m) :
    Pay (Inc E (I ∪ J)) R (U ∪ V) (k + m) := by rw [inc_union]; exact h.union h'

lemma Intact.one (h : Intact O E I) (hx : x ∈ I) (R : Finset α) :
    Pay (Inc E I) R {x} 3 := by
  obtain ⟨hf,hc⟩ := h
  obtain ⟨b,hb,rfl⟩ := hf.frame
  obtain ⟨T,_,ht,hx',hcov⟩ := b.one hx
  rw [hb.intact hc]
  exact Pay.intro hcov ht.le (Finset.singleton_subset_iff.mpr hx') R

lemma Frame.On.pair_pay {b : Frame α} (h : b.On O E) (hc : credit E b.int = 2)
    (hx : x ∈ b.int) (hy : y ∈ b.int) :
    ∃ u ∈ b.ext, ∀ R : Finset α, u ∈ R → Pay (Inc E b.int) R {x,y} 3 := by
  obtain ⟨u,hu,T,_,ht,hcov,hx',hy'⟩ := b.prescribed_pair hx hy
  rw [h.intact hc]
  refine ⟨u,hu,fun R hr => ⟨T,ht.le,enlarge hcov ?_,?_⟩⟩
  · exact Finset.insert_subset (Finset.mem_union_right _ hr) Finset.subset_union_left
  exact Finset.insert_subset (Finset.mem_union_left _ hx')
    (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hy'))

lemma Frame.On.short_pay {b : Frame α} (h : b.On O E) (hc : credit E b.int = 2)
    (hu : b.ext ⊆ R) : Pay (Inc E b.int) R ∅ 2 := by
  obtain ⟨T,_,ht,hcov⟩ := b.two_with_ends
  rw [h.intact hc]
  exact ⟨T,ht.le,enlarge hcov (Finset.union_subset_union (Finset.Subset.refl _) hu),
    Finset.empty_subset _⟩

lemma Challenge.available_one (h : Challenge O E) (ha : Scored O E I)
    (h0 : 0 ≤ excess O E) (hx : x ∈ verts E) (hn : x ∉ I) : Available (del E I) x := by
  have hh := h.ask_outside ha.singleton (Finset.singleton_nonempty I) hx
    (by simpa [verts]) (by rw [Finset.card_singleton]; omega)
  simpa [verts] using hh

theorem Challenge.intact_two (h : Challenge O E) (h0 : 0 ≤ excess O E)
    (ha : Intact O E I) (hx : x ∈ I) (hy : y ∈ verts E) : Compatible E x y := by
  rw [←ask_pair]
  obtain ⟨hf,hc⟩ := ha
  obtain ⟨b,hb,rfl⟩ := hf.frame
  have hi : Intact O E b.int := ⟨hb.fits,hc⟩
  have hk := hb.drop hi.scored.2 h.piece
  by_cases hy' : y ∈ b.int
  · obtain ⟨u,hu,ha⟩ := hb.pair_pay hc hx hy'
    obtain ⟨R,hr,hx'⟩ := h.available_one hi.scored h0 (hb.ends hu)
      (Finset.disjoint_left.mp b.disj hu)
    exact (ha R hx').finish hr hk
  obtain ⟨R,hr,hyR⟩ := h.available_one hi.scored h0 hy hy'
  apply ((hi.one hx R).mono (Finset.Subset.refl _) _).finish hr hk
  simp [Finset.insert_subset_iff,hyR]

lemma Frame.On.end_high {b : Frame α} (hb : b.On O E) (hc : credit E b.int = 2)
    (h : Challenge O E) (h0 : 0 ≤ excess O E) (hx : x ∈ b.ext) : 2 ≤ deg E x := by
  obtain ⟨R,hr,hrx⟩ := h.available_one (show Scored O E b.int from
    ⟨hb.fits,by omega⟩) h0 (hb.ends hx) (Finset.disjoint_left.mp b.disj hx)
  obtain ⟨e,he,hxe⟩ := mem_verts.mp (hr.sub hrx)
  have hverts : b.ext ⊆ verts b.rows := by
    have hh : b.On b.rows b.rows := by simp [Frame.On]
    exact hh.ends
  obtain ⟨f,hf,hxf⟩ := mem_verts.mp (hverts hx)
  have hne : e ≠ f := fun eq => b.touch hf (eq ▸ (mem_del.mp he).2)
  exact Finset.one_lt_card.mpr ⟨e,Finset.mem_filter.mpr ⟨(mem_del.mp he).1,hxe⟩,
    f,Finset.mem_filter.mpr ⟨hb.sub hf,hxf⟩,hne⟩

lemma Frame.On.ends_out {b : Frame α} (hb : b.On O E) (_hc : credit E b.int = 2)
    (hJ : Intact O E J) (hd : Disjoint b.int J) : Disjoint b.ext J := by
  obtain ⟨hj,hh⟩ := hJ
  obtain ⟨c,hc',rfl⟩ := hj.frame
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  have hverts : b.ext ⊆ verts b.rows :=
    (show b.On b.rows b.rows by simp [Frame.On]).ends
  obtain ⟨e,he,hxe⟩ := mem_verts.mp (hverts hx)
  have he' : e ∈ c.rows := by
    rw [←hc'.intact hh]
    exact mem_inc.mpr ⟨hb.sub he,Finset.not_disjoint_iff.mpr ⟨x,hxe,hx'⟩⟩
  have hm : ∀ (d : Frame α), e ∈ d.rows → 2 ≤ (e ∩ d.int).card := by
    intro d hde
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hde
    unfold Frame.int Block.inside
    rw [←Finset.image_inter _ _ d.inj, Finset.card_image_of_injective _ d.inj]
    exact (Block.leaves d.t).2 f hf
  have hk := hm b he
  have hl := hm c he'
  have hs : (e ∩ b.int) ∪ (e ∩ c.int) ⊆ e :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hsum := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint (hd.mono Finset.inter_subset_right
    Finset.inter_subset_right)] at hsum
  have hthree : e.card = 3 := by
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_image_of_injective _ b.inj]
    have hu : ∀ t, ∀ f ∈ Block.base t, f.card = 3 := by decide +kernel
    exact hu _ _ hf
  omega

lemma Scored.ne (hi : Scored O E I) (hd : Disjoint I J) : I ≠ J := by
  rintro rfl
  obtain ⟨x,hx⟩ := hi.1.nonempty
  exact Finset.disjoint_left.mp hd hx hx

lemma Challenge.double_drop (h : Challenge O E) (h0 : 0 ≤ excess O E)
    (ha : Scored O E I) (hb : Scored O E J) (hd : Disjoint I J) :
    τ E = τ (del E (I ∪ J)) + 6 := by
  have hh := h.drop (ha.pair hb hd) (Finset.insert_nonempty ..)
    (by rw [Finset.card_pair (ha.ne hd)]; decide) h0
  rw [Finset.card_pair (ha.ne hd)] at hh
  simpa [verts,Finset.biUnion_insert] using hh

lemma Challenge.double_available (h : Challenge O E) (ha : Scored O E I) (hb : Scored O E J)
    (hd : Disjoint I J) (hx : x ∈ verts E) (hn : x ∉ I ∪ J)
    (hprice : 3 ≤ excess O E + (deg E x : ℤ)) : Available (del E (I ∪ J)) x := by
  have hh := h.ask_outside (ha.pair hb hd) (Finset.insert_nonempty ..) hx
    (by simpa [verts,Finset.biUnion_insert] using hn) (by rw [Finset.card_pair (ha.ne hd)]; omega)
  simpa [verts,Finset.biUnion_insert] using hh

theorem Challenge.intact_double (h : Challenge O E) (h0 : 1 ≤ excess O E)
    (ha : Intact O E I) (hb : Intact O E J) (hd : Disjoint I J)
    (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ J) : Ask E {x,y,z} := by
  obtain ⟨hf,hc⟩ := ha
  obtain ⟨b,hb',rfl⟩ := hf.frame
  have hi : Intact O E b.int := ⟨hb'.fits,hc⟩
  obtain ⟨u,hu,hpay⟩ := hb'.pair_pay hc hx hy
  have hhigh := hb'.end_high hc h (by omega) hu
  obtain ⟨T,ht,hu'⟩ := h.double_available hi.scored hb.scored hd (hb'.ends hu)
    (Finset.disjoint_left.mp (Finset.disjoint_union_right.mpr
      ⟨b.disj,hb'.ends_out hc hb hd⟩) hu) (by omega)
  apply (((hpay T hu').adjoin (hb.one hz T)).finish ht
    (h.double_drop (by omega) hi.scored hb.scored hd)).mono
  simp

theorem Challenge.intact_extra (h : Challenge O E) (h0 : 2 ≤ excess O E)
    (ha : Intact O E I) (hb : Intact O E J) (hd : Disjoint I J)
    (hx : x ∈ I) (hy : y ∈ J) (hz : z ∈ verts E) : Ask E {x,y,z} := by
  by_cases hi : z ∈ I
  · apply (h.intact_double (by omega) ha hb hd hx hi hy).mono
    simp [Finset.insert_subset_iff]
  by_cases hj : z ∈ J
  · apply (h.intact_double (by omega) hb ha hd.symm hy hj hx).mono
    simp [Finset.insert_subset_iff]
  have hp := deg_pos hz
  obtain ⟨T,ht,hz'⟩ := h.double_available ha.scored hb.scored hd hz
    (by simp [hi,hj]) (by omega)
  apply (((ha.one hx T).adjoin (hb.one hy T)).mono (Finset.Subset.refl _) _).finish ht
    (h.double_drop (by omega) ha.scored hb.scored hd)
  simp [Finset.insert_subset_iff,hz']

end Liu757

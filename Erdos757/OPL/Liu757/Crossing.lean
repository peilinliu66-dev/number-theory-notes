module

public import OPL.Liu757.Activation

@[expose] public section

/-!
# Crossings of two defective blocks
An extra incidence of one block which is a base incidence of the other
lies on an actual end. A two-cycle of these end identifications is
excluded by one critical saving and the table for the four inner rows.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


variable {a b : Frame α} {i j : α}

lemma Frame.labels (he : e ∈ a.rows) (hx : x ∈ e) : x ∈ a.int ∪ a.ext := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
  rcases Finset.mem_union.mp (Block.all_labels a.t _ hd hr) with h|h
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

lemma Frame.mid_in (he : e ∈ a.mid) : e ⊆ a.int := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
  exact Finset.image_subset_image (Finset.mem_filter.mp hd).2

lemma Frame.On.mid_del (ha : a.On O E) (hd : Disjoint a.int U) :
    a.mid ⊆ del E U := by
  intro e he
  exact mem_del.mpr ⟨ha.sub (a.mid_sub he),hd.mono_left (Frame.mid_in he)⟩

lemma Frame.few_uni (h : IsTransversal a.mid T) (hc : (T ∩ a.int).card ≤ 2) :
    T ∩ a.int ⊆ a.uni := by
  rw [←a.read_eq]
  exact Finset.image_subset_image (Block.twins_valid _ _ (a.few h hc)).2.1

lemma Frame.Extra.across (he : a.Extra E e x) (hd : Disjoint a.int b.int)
    (hm : e ∈ b.rows) : x ∈ b.ext :=
  (Finset.mem_union.mp (Frame.labels hm he.in_edge)).resolve_left
    (Finset.disjoint_left.mp hd he.inside)

lemma Frame.Extra.or_row (he : a.Extra E e x) (hf : b.Extra E f y) (hne : e ≠ f) :
    Disjoint e b.int ∨ e ∈ b.rows := by
  by_cases hh : Disjoint e b.int
  · exact .inl hh
  have hrow := mem_inc.mpr ⟨he.live,hh⟩
  rw [hf.row] at hrow
  exact .inr ((Finset.mem_insert.mp hrow).resolve_left hne)

lemma Frame.Extra.hit_from (ha : a.On O E) (hf : b.Extra E f y)
    (hd : Disjoint a.int b.int) (h₁ : z ∈ a.ext) (h₂ : z ∈ b.int) :
    f ∈ a.rows ∧ z = y := by
  obtain ⟨g,hg,hzg⟩ := mem_verts.mp (a.vext h₁)
  have hg' := mem_inc.mpr ⟨ha.sub hg, Finset.not_disjoint_iff.mpr ⟨z,hzg,h₂⟩⟩
  rw [hf.row] at hg'
  have heq := (Finset.mem_insert.mp hg').resolve_right (Finset.disjoint_left.mp
    (Frame.rows_disj hd) hg)
  subst g
  exact ⟨hg,Finset.mem_singleton.mp (show z ∈ ({y} : Finset α) by
    rw [←hf.one]; exact Finset.mem_inter.mpr ⟨hzg,h₂⟩)⟩

lemma Frame.Extra.end_away (ha : a.On O E) (hf : b.Extra E f y)
    (hd : Disjoint a.int b.int) (hn : f ∉ a.rows) : Disjoint a.ext b.int :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ => hn (hf.hit_from ha hd h₁ h₂).1

lemma Frame.Extra.rows_del (ha : a.On O E) (hf : b.Extra E f y)
    (hd : Disjoint a.int b.int) (hn : f ∉ a.rows) : a.rows ⊆ del E b.int := by
  intro g hg
  refine mem_del.mpr ⟨ha.sub hg,Finset.disjoint_left.mpr ?_⟩
  intro z hz hz'
  exact Finset.disjoint_left.mp (hf.end_away ha hd hn)
    ((Finset.mem_union.mp (Frame.labels hg hz)).resolve_left (Finset.disjoint_right.mp hd hz')) hz'

lemma Frame.Extra.cross_inc (he : a.Extra E e x) (hf : b.Extra E f y)
    (hm : e ∈ b.rows) (hn : f ∈ a.rows) : Inc E (a.int ∪ b.int) = a.rows ∪ b.rows := by
  rw [inc_union,he.row,hf.row]
  ext g
  simp only [Finset.mem_union, Finset.mem_insert]
  grind

lemma Frame.On.no_two_cycle (ha : a.On O E) (hb : b.On O E)
    (h : Piece E) (h₁ : credit E a.int = 1) (h₂ : credit E b.int = 1)
    (hd : Disjoint a.int b.int) (he : a.Extra E e x) (hf : b.Extra E f y)
    (hm : e ∈ b.rows) (hn : f ∈ a.rows) : False := by
  obtain ⟨T,ht,hs,_⟩ := ha.save_extra h h₁ he
  have hy := hs (hf.across hd.symm hn)
  have hcost : 3 ≤ (T ∩ b.int).card := by
    by_contra! kk
    have hm' := ht.1.mono (hb.mid_del hd.symm)
    exact (hb.extra_forbidden h h₂ hf).2
      (Frame.few_uni hm' (by omega) (Finset.mem_inter.mpr ⟨hy,hf.inside⟩))
  have hcover := shrink (ht.1.mono (del_subset (del E a.int) b.int))
  rw [del_del] at hcover
  have hs' : a.ext ⊆ {y} ∪ (T \ b.int) := by
    intro z hz
    by_cases hzb : z ∈ b.int
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (hf.hit_from ha hd hz hzb).2)
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hs hz,hzb⟩)
  have hp := (b.pay hf.inside (T \ b.int)).chain (a.plain hs')
  rw [Finset.union_comm b.rows,←he.cross_inc hf hm hn] at hp
  obtain ⟨R,hr,hr',_⟩ := hp
  have tr := join_covers (enlarge hcover (Finset.subset_union_right (s₁:=R))) hr'
  rw [combine] at tr
  have hh := (tau_le tr).trans (Finset.card_union_le ..)
  have hd' := ha.drop (by omega) h
  have hc := Finset.card_sdiff_add_card_inter T b.int
  rw [ht.2] at hc
  omega

theorem Challenge.one_cross (h : Challenge O E) (h0 : 0 ≤ excess O E)
    (ha : Scored O E a.int) (hb : Scored O E b.int) (hd : Disjoint a.int b.int)
    (he : a.Extra E e x) (hf : b.Extra E f y) (hm : e ∈ b.rows) (hn : Disjoint f a.int)
    (hi : i ∈ a.int) (hj : j ∈ b.int) : Compatible E i j := by
  have hfr : Front E (a.int ∪ b.int) f y := by rw [Finset.union_comm]; exact hf.front hn
  obtain ⟨T,ht,hf'⟩ := can_single.mp (h.hit_pair h0 ha hb hd hfr)
  have hp := (a.pay hi T).union (hf.hit hj (hit_expand hf' Finset.sdiff_subset))
  have hs : Inc E (a.int ∪ b.int) = a.rows ∪ Inc E b.int := by
    rw [inc_union,he.row,hf.row]
    ext g
    simp only [Finset.mem_insert,Finset.mem_union]
    grind
  rw [←hs] at hp
  exact hp.finish_two ht (h.double_drop h0 ha hb hd)

end Liu757

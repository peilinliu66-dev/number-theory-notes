module

public import OPL.Liu757.Frame

@[expose] public section

/-!
# Deleting one scored block and restoring a cover
See Liu §2. A saving on an end edge wastes at least two points
inside the block, regardless of the other edges in the ambient family.
-/
namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E B A F G : Family α}
  {e I U T V : Finset α} {x y : α}

lemma inc_del (E : Family α) (I : Finset α) : E \ del E I = Inc E I := by
  ext p
  simp only [mem_inc,mem_del,Finset.mem_sdiff]
  tauto

lemma combine (E : Family α) (I : Finset α) : del E I ∪ Inc E I = E := by
  rw [←inc_del,Finset.union_sdiff_of_subset (del_subset E I)]

lemma shrink (ht : IsTransversal (del E I) T) : IsTransversal (del E I) (T \ I) := by
  intro e he
  obtain ⟨x,hx⟩ := ht e he
  obtain ⟨hxe,hxt⟩ := Finset.mem_inter.mp hx
  exact ⟨x,Finset.mem_inter.mpr ⟨hxe,Finset.mem_sdiff.mpr
    ⟨hxt,Finset.disjoint_left.mp (mem_del.mp he).2 hxe⟩⟩⟩

lemma enlarge (ht : IsTransversal E T) (h : T ⊆ U) : IsTransversal E U := by
  intro e he
  obtain ⟨x,hx⟩ := ht e he
  exact ⟨x,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,h (Finset.mem_inter.mp hx).2⟩⟩

lemma join_covers (ht : IsTransversal E T) (hu : IsTransversal F T) :
    IsTransversal (E ∪ F) T := by simpa using ht.union hu

lemma optimal (ht : IsTransversal E T) (hl : T.card ≤ τ E) : Minimum E T :=
  ⟨ht,hl.antisymm (tau_le ht)⟩

lemma unavailable (hc : Clean E) (hx : ¬ Available E x) : τ (del E {x}) = τ E := by
  apply (hc.tau_mono (del_subset ..)).antisymm
  by_contra! hh
  obtain ⟨T,ht⟩ := (hc.mono (del_subset E {x})).opt
  have hk := Finset.card_union_le T {x}
  rw [ht.2,Finset.card_singleton] at hk
  exact hx ⟨_,optimal ht.1.of_del (by omega),Finset.mem_union_right _ (by simp)⟩

lemma restore (h : IsTransversal (del E I) T) (h' : IsTransversal (Inc E I) U) :
    IsTransversal E (T ∪ U) := combine E I ▸ (h.union h')

lemma erase_at (hc : e ∈ Inc E I) : del E I ⊆ E.erase e := by
  intro f hf
  obtain ⟨hf,hd⟩ := mem_del.mp hf
  exact Finset.mem_erase.mpr ⟨fun heq => (mem_inc.mp hc).2 (heq ▸ hd),hf⟩

namespace Frame

variable {b : Frame α}

lemma On.contacts (h : b.On O E) : b.rows ⊆ Inc E b.int := by
  intro e he
  exact mem_inc.mpr ⟨h.sub he,b.touch he⟩

lemma On.remainder (h : b.On O E) : del E b.int ⊂ E :=
  (Finset.ssubset_iff_of_subset (del_subset ..)).mpr (by
    obtain ⟨e,he,_⟩ := b.mid_avoid
    exact ⟨e,h.sub he,fun hk => b.touch he (mem_del.mp hk).2⟩)

lemma On.drop_lb (h : b.On O E) (hp : Piece E) : τ (del E b.int) + 3 ≤ τ E := by
  obtain ⟨e,he,hn⟩ := b.mid_avoid
  obtain ⟨T,ht,hc,_⟩ := hp.crit.saving hp.clean (h.sub he)
  have hm : b.mid ⊆ E.erase e := fun f hf =>
    Finset.mem_erase.mpr ⟨fun heq => hn (heq ▸ hf),h.sub (b.mid_sub hf)⟩
  have ha := b.mid_lower (ht.1.mono hm)
  have hb := tau_le (shrink (ht.1.mono (erase_at (h.contacts he))))
  have hsum := Finset.card_sdiff_add_card_inter T b.int
  omega

lemma On.extra_count (h : b.On O E) (hc : 0 < credit E b.int) :
    (pos (E \ b.rows) b.int).card + credit E b.int = 2 := by
  have hh := pos_diff h.sub b.int
  rw [b.sixteen] at hh
  unfold credit at *
  omega

lemma On.intact (h : b.On O E) (hc : credit E b.int = 2) :
    Inc E b.int = b.rows := by
  apply Finset.Subset.antisymm _ h.contacts
  intro e he
  by_contra hn
  obtain ⟨he,hd⟩ := mem_inc.mp he
  obtain ⟨x,hxe,hx⟩ := Finset.not_disjoint_iff.mp hd
  have hh := h.extra_count (by omega)
  have hk := Finset.card_pos.mpr (show (pos (E \ b.rows) b.int).Nonempty from
    ⟨(e,x),mem_pos.mpr ⟨Finset.mem_sdiff.mpr ⟨he,hn⟩,hx,hxe⟩⟩)
  omega

structure Extra (b : Frame α) (E : Family α) (e : Finset α) (x : α) : Prop where
  live : e ∈ E
  out : e ∉ b.rows
  row : Inc E b.int = insert e b.rows
  one : e ∩ b.int = {x}

lemma Extra.in_edge (h : b.Extra E e x) : x ∈ e :=
  (Finset.mem_inter.mp (show x ∈ e ∩ b.int by rw [h.one]; simp)).1

lemma Extra.inside (h : b.Extra E e x) : x ∈ b.int :=
  (Finset.mem_inter.mp (show x ∈ e ∩ b.int by rw [h.one]; simp)).2

lemma Extra.inc (h : b.Extra E e x) : e ∈ Inc E b.int := by rw [h.row]; simp

theorem On.defect (h : b.On O E) (hc : credit E b.int = 1) :
    ∃ e x, b.Extra E e x := by
  have hu := h.extra_count (by omega)
  obtain ⟨⟨e,x⟩,he⟩ := Finset.card_eq_one.mp
    (show (pos (E \ b.rows) b.int).card = 1 by omega)
  have hh : (e,x) ∈ pos (E \ b.rows) b.int := by rw [he]; simp
  obtain ⟨he',hx,hxe⟩ := mem_pos.mp hh
  obtain ⟨hlive,hout⟩ := Finset.mem_sdiff.mp he'
  refine ⟨e,x,hlive,hout,?_,?_⟩
  · apply Finset.Subset.antisymm _
      (Finset.insert_subset (mem_inc.mpr ⟨hlive,Finset.not_disjoint_iff.mpr ⟨x,hxe,hx⟩⟩)
        h.contacts)
    intro f hf
    by_cases hf' : f ∈ b.rows
    · exact Finset.mem_insert_of_mem hf'
    obtain ⟨hf,hd⟩ := mem_inc.mp hf
    obtain ⟨y,hyf,hy⟩ := Finset.not_disjoint_iff.mp hd
    have hmem : (f,y) ∈ pos (E \ b.rows) b.int :=
      mem_pos.mpr ⟨Finset.mem_sdiff.mpr ⟨hf,hf'⟩,hy,hyf⟩
    rw [he] at hmem
    exact Finset.mem_insert.mpr (.inl (congrArg Prod.fst (Finset.mem_singleton.mp hmem)))
  · apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨Finset.mem_inter.mpr ⟨hxe,hx⟩,?_⟩
    intro y hy
    obtain ⟨hye,hyi⟩ := Finset.mem_inter.mp hy
    have hmem : (e,y) ∈ pos (E \ b.rows) b.int := mem_pos.mpr ⟨he',hyi,hye⟩
    rw [he] at hmem
    exact congrArg Prod.snd (Finset.mem_singleton.mp hmem)

lemma On.trio (h : b.On O E) (hc : 0 < credit E b.int) :
    ∃ U ⊆ b.int, U.card = 3 ∧ IsTransversal (Inc E b.int) U := by
  rcases (show Scored O E b.int from ⟨h.fits,hc⟩).cases with h₁|h₂
  · rw [h.intact h₁.2]
    exact b.three
  · obtain ⟨e,x,he⟩ := h.defect h₂.2
    obtain ⟨U,hu,hc',hxu,ht⟩ := b.one he.inside
    refine ⟨U,hu,hc',?_⟩
    rw [he.row]
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|hf
    · exact ⟨x,Finset.mem_inter.mpr ⟨he.in_edge,hxu⟩⟩
    exact ht _ hf

theorem On.drop (h : b.On O E) (hc : 0 < credit E b.int) (hp : Piece E) :
    τ E = τ (del E b.int) + 3 := by
  apply le_antisymm _ (h.drop_lb hp)
  obtain ⟨U,_,hu,ht⟩ := h.trio hc
  obtain ⟨T,ht'⟩ := (hp.clean.mono (del_subset E b.int)).opt
  exact (tau_le (restore ht'.1 ht)).trans ((Finset.card_union_le ..).trans_eq (by rw [ht'.2,hu]))

lemma On.save_extra (h : b.On O E) (hp : Piece E) (hc : credit E b.int = 1)
    (he : b.Extra E e x) :
    ∃ T, Minimum (del E b.int) T ∧ b.ext ⊆ T ∧ Disjoint T e := by
  obtain ⟨T,ht,hsize,hd⟩ := hp.crit.saving hp.clean he.live
  have htr := shrink (ht.1.mono (erase_at he.inc))
  have hcost := tau_le htr
  have hbase := ht.1.mono (show b.rows ⊆ E.erase e from
    fun _ hf => Finset.mem_erase.mpr ⟨fun heq => he.out (heq ▸ hf),h.sub hf⟩)
  have hl := b.mid_lower (hbase.mono b.mid_sub)
  have hs := Finset.card_sdiff_add_card_inter T b.int
  have hh := h.drop (by omega) hp
  have ht' := b.forces hbase (by omega)
  exact ⟨_,optimal htr (by omega),fun _ hu => Finset.mem_sdiff.mpr
    ⟨ht' hu,Finset.disjoint_left.mp b.disj hu⟩,hd.mono_left Finset.sdiff_subset⟩

theorem On.extra_forbidden (h : b.On O E) (hp : Piece E) (hc : credit E b.int = 1)
    (he : b.Extra E e x) : Disjoint b.ext e ∧ x ∉ b.uni := by
  obtain ⟨T,ht,hs,hd⟩ := h.save_extra hp hc he
  refine ⟨hd.mono_left hs,?_⟩
  intro hx
  obtain ⟨U,_,hu,hx',hcov⟩ := b.universal_with_ends hx
  have hk : IsTransversal E (T ∪ U) := by
    rw [← combine E b.int,he.row]
    apply join_covers (enlarge ht.1 Finset.subset_union_left)
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|hf
    · exact ⟨x,Finset.mem_inter.mpr ⟨he.in_edge,Finset.mem_union_right _ hx'⟩⟩
    exact enlarge hcov (Finset.union_subset Finset.subset_union_right
      (hs.trans Finset.subset_union_left)) f hf
  have hcost := (tau_le hk).trans (Finset.card_union_le ..)
  have hτ := h.drop (by omega) hp
  rw [ht.2,hu] at hcost
  omega

end Frame

end Liu757

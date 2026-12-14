module

public import OPL.Liu757.Pivot

@[expose] public section

/-!
# The two end positions and separate extra rows
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


variable {a b : Frame α}

lemma Frame.weight (b : Frame α) (he : e ∈ b.rows) : 2 ≤ (e ∩ b.int).card := by
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp he
  have hk := (Block.leaves b.t).2 s hs
  have hin : (s ∩ Block.interior).image b.g ⊆ s.image b.g ∩ b.int :=
    Finset.subset_inter (Finset.image_subset_image Finset.inter_subset_left)
      (Finset.image_subset_image Finset.inter_subset_right)
  have hh := Finset.card_le_card hin
  rw [Finset.card_image_of_injective _ b.inj] at hh
  omega

lemma Frame.row_size (b : Frame α) (he : e ∈ b.rows) : e.card = 3 := by
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp he
  rw [Finset.card_image_of_injective _ b.inj]
  have hk : ∀ t, ∀ s ∈ Block.base t, s.card = 3 := by decide +kernel
  exact hk _ _ hs

lemma Frame.rows_disj (hd : Disjoint a.int b.int) : Disjoint a.rows b.rows := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  have hk := Finset.card_le_card (Finset.inter_subset_left (s₁:=e) (s₂:=a.int ∪ b.int))
  rw [Finset.inter_union_distrib_left,Finset.card_union_of_disjoint
    (hd.mono Finset.inter_subset_right Finset.inter_subset_right)] at hk
  have h₁ := a.weight he
  have h₂ := b.weight hf
  have h₃ := a.row_size he
  omega

lemma Frame.vext (b : Frame α) (hx : x ∈ b.ext) : x ∈ verts b.rows :=
  (show b.On b.rows b.rows by simp [Frame.On]).ends hx

lemma Frame.two_pos (b : Frame α) (hd : Disjoint b.int V) :
    (pos b.rows V).card ≤ 2 := by
  have hp := pos_bound (E:=b.rows) (I:=b.int ∪ V) (fun e he =>
    (Finset.card_le_card Finset.inter_subset_left).trans_eq (b.row_size he))
  rw [pos_add _ hd,b.sixteen,b.six] at hp
  omega

lemma Frame.one_pos (b : Frame α) (hd : Disjoint b.int V) (hx : x ∈ b.ext)
    (hn : x ∉ V) : (pos b.rows V).card ≤ 1 := by
  have hp := b.two_pos (Finset.disjoint_union_right.mpr ⟨hd,
    Finset.disjoint_singleton_right.mpr (Finset.disjoint_left.mp b.disj hx)⟩)
  rw [pos_add _ (Finset.disjoint_singleton_right.mpr hn),pos_singleton] at hp
  have hh := deg_pos (b.vext hx)
  omega

lemma pos_union_le (F G : Family α) (T : Finset α) :
    (pos (F ∪ G) T).card ≤ (pos F T).card + (pos G T).card := by
  rw [pos_edges]
  exact Finset.card_union_le ..

lemma Exterior.bound (E : Family α) (U V : Finset α) (F : Family α)
    (h : Inc E U ⊆ F ∪ {e,f}) (he : Disjoint V e) (hf : Disjoint V f) :
    (pos (Inc E U) V).card ≤ (pos F V).card := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hi,hv,hx⟩ := mem_pos.mp hp
  refine mem_pos.mpr ⟨?_,hv,hx⟩
  rcases Finset.mem_union.mp (h hi) with ha|ha
  · exact ha
  rcases Finset.mem_insert.mp ha with h₁|h₂
  · exact False.elim (Finset.disjoint_left.mp he hv (h₁ ▸ hx))
  exact False.elim (Finset.disjoint_left.mp hf hv ((Finset.mem_singleton.mp h₂) ▸ hx))

structure Apart (E : Family α) (a b : Frame α) (e f : Finset α) (x y : α) : Prop where
  disj : Disjoint a.int b.int
  left : a.Extra E e x
  right : b.Extra E f y
  away : Disjoint e b.int
  back : Disjoint f a.int

lemma Apart.swap (h : Apart E a b e f x y) : Apart E b a f e y x :=
  ⟨h.disj.symm,h.right,h.left,h.back,h.away⟩

lemma Frame.Extra.front (he : a.Extra E e x) (hh : Disjoint e I) :
    Front E (a.int ∪ I) e x := by
  refine ⟨he.live,?_⟩
  rw [Finset.inter_union_distrib_left,he.one,Finset.disjoint_iff_inter_eq_empty.mp hh,Finset.union_empty]

lemma Apart.le (h : Apart E a b e f x y) : Front E (a.int ∪ b.int) e x :=
  h.left.front h.away

lemma Apart.re (h : Apart E a b e f x y) : Front E (a.int ∪ b.int) f y :=
  by rw [Finset.union_comm]; exact h.swap.le

lemma Apart.split (h : Apart E a b e f x y) : Disjoint (Inc E a.int) (Inc E b.int) := by
  apply Finset.disjoint_left.mpr
  intro g hg hk
  have hn : g ≠ e := fun eq => (mem_inc.mp hk).2 (eq ▸ h.away)
  have hm : g ≠ f := fun eq => (mem_inc.mp hg).2 (eq ▸ h.back)
  rw [h.left.row] at hg
  rw [h.right.row] at hk
  exact Finset.disjoint_left.mp (Frame.rows_disj h.disj)
    ((Finset.mem_insert.mp hg).resolve_left hn) ((Finset.mem_insert.mp hk).resolve_left hm)

lemma Apart.fourteen (h : Apart E a b e f x y) : (Inc E (a.int ∪ b.int)).card = 14 := by
  rw [inc_union,Finset.card_union_of_disjoint h.split,h.left.row,h.right.row,
    Finset.card_insert_of_notMem h.left.out,Finset.card_insert_of_notMem h.right.out,a.six,b.six]

lemma Apart.enclose (h : Apart E a b e f x y) : Inc E (a.int ∪ b.int) ⊆ a.rows ∪ b.rows ∪ {e,f} := by
  rw [inc_union,h.left.row,h.right.row]
  intro g hg
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at *
  tauto

lemma Apart.limit (h : Apart E a b e f x y) (hd : Disjoint V (a.int ∪ b.int))
    (he : Disjoint V e) (hf : Disjoint V f) :
    (pos (Inc E (a.int ∪ b.int)) V).card ≤ 4 := by
  apply le_trans (Exterior.bound _ _ _ _ h.enclose he hf)
  apply le_trans (pos_union_le _ _ _)
  exact Nat.add_le_add (a.two_pos (hd.symm.mono_left Finset.subset_union_left))
    (b.two_pos (hd.symm.mono_left Finset.subset_union_right))

lemma Apart.choose_end (h : Apart E a b e f x y) (hd : Disjoint V (a.int ∪ b.int))
    (he : Disjoint V e) (hf : Disjoint V f) (hp : 3 ≤ (pos (Inc E (a.int ∪ b.int)) V).card)
    {u v : α} (hu : u ∈ a.ext) (hv : v ∈ b.ext) : u ∈ V ∨ v ∈ V := by
  by_contra! hh
  have hk := hp.trans ((Exterior.bound _ _ _ _ h.enclose he hf).trans (pos_union_le ..))
  have h₁ := a.one_pos (hd.symm.mono_left Finset.subset_union_left) hu hh.1
  have h₂ := b.one_pos (hd.symm.mono_left Finset.subset_union_right) hv hh.2
  omega

end Liu757

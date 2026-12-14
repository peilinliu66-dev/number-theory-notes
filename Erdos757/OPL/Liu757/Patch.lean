module

public import OPL.Liu757.LinksBill

@[expose] public section

/-!
# Building an admissible replacement
The one allowed ordinary row is an actual old row e. Every other new
row is marked, even if it accidentally carries an old unused label.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


lemma deg_subset (hs : F ⊆ E) (x : α) : deg F x ≤ deg E x :=
  Finset.card_le_card (Finset.filter_subset_filter _ hs)

lemma deg_union (hd : Disjoint F G) (x : α) : deg (F ∪ G) x = deg F x + deg G x := by
  simpa only [pos_singleton] using pos_add_edges {x} hd

lemma inc_disj (E : Family α) (U : Finset α) : Disjoint (Inc E U) (del E U) :=
  by rw [←inc_del]; exact Finset.sdiff_disjoint

lemma deg_del_inc (E : Family α) (U : Finset α) (x : α) :
    deg E x = deg (del E U) x + deg (Inc E U) x := by
  rw [←deg_union (inc_disj E U).symm,combine]

lemma Frame.high (b : Frame α) (hx : x ∈ b.int) : 2 ≤ deg b.rows x := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  let D := (Block.base b.t).filter (fun e => i ∈ e)
  have hs : D.image (Finset.image b.g) ⊆ b.rows.filter (fun e => b.g i ∈ e) := by
    intro f hf
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hk,hi⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hk,Finset.mem_image_of_mem _ hi⟩
  have hh := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ (Finset.image_injective b.inj)] at hh
  exact (Block.interior_deg b.t _ hi).trans hh

lemma Fits.high (hf : Fits Q M I) (hx : x ∈ I) : 2 ≤ deg (M ∩ Q) x := by
  obtain ⟨b,hb,rfl⟩ := hf.frame
  exact (b.high hx).trans (deg_subset hb x)

def patchLabel (O E : Family α) (U e : Finset α) : Family α :=
  O ∩ insert e (del E U)

lemma patchLabel_sub (O : Family α) (U : Finset α) (he : e ∈ E) :
    patchLabel O E U e ⊆ E ∩ O := by
  intro f hf
  obtain ⟨ho,hf⟩ := Finset.mem_inter.mp hf
  exact Finset.mem_inter.mpr ⟨Finset.insert_subset he (del_subset ..) hf,ho⟩

lemma patchLabel_degree (O E : Family α) (e : Finset α) (hx : x ∈ U) :
    deg (patchLabel O E U e) x ≤ 1 := by
  apply le_trans _ (Finset.card_singleton e).le
  apply Finset.card_le_card
  intro f hf
  obtain ⟨hf,hx'⟩ := Finset.mem_filter.mp hf
  rcases Finset.mem_insert.mp (Finset.mem_inter.mp hf).2 with rfl|hd
  · exact Finset.mem_singleton_self _
  exact False.elim (Finset.disjoint_left.mp (mem_del.mp hd).2 hx' hx)

lemma patch_size (hu : U ⊆ verts E) (hn : verts N ⊆ (verts E \ U) ∪ T) :
    (verts (del E U ∪ N)).card + U.card ≤ (verts E).card + T.card := by
  have hh : verts (del E U) ⊆ verts E \ U := fun _ hx => Finset.mem_sdiff.mpr
    ⟨verts_mono (del_subset ..) hx,Finset.disjoint_left.mp (verts_del_disjoint ..) hx⟩
  have hs := Finset.union_subset (hh.trans (Finset.subset_union_left (s₂:=T))) hn
  have hk := (Finset.card_le_card hs).trans (Finset.card_union_le ..)
  have hc := Finset.card_sdiff_add_card_eq_card hu
  rw [verts_union]
  omega

lemma Admiss.patch (ha : Admiss O E) (he : e ∈ E) (hn : Clean N)
    (hc : ∀ f ∈ N, f.card ≤ 3) (hd : Disjoint N (del E U))
    (hsize : N.card < (Inc E U).card)
    (hw : (verts (del E U ∪ N)).card ≤ (verts E).card)
    (hcount : ∀ x, x ∉ U → deg N x ≤ deg (Inc E U) x) :
    Amend O E (patchLabel O E U e) (del E U ∪ N) U := by
  have hg := patchLabel_sub O U he
  constructor
  · constructor
    · intro f hf
      rcases Finset.mem_union.mp hf with hf|hf
      · exact ha.clean _ (del_subset _ _ hf)
      · exact hn _ hf
    · intro f hf
      rcases Finset.mem_union.mp hf with hf|hf
      · exact ha.size _ (del_subset _ _ hf)
      · exact hc _ hf
    · exact ha.ordinary.mono (Finset.inter_subset_right.trans hg)
  · have hk := inc_card_add_del E U
    unfold measure
    rw [Finset.card_union_of_disjoint hd.symm]
    omega
  · intro f hf
    simp [patchLabel,hf]
  · intro I hi
    refine ⟨hi.mono (Finset.inter_subset_right.trans hg),Finset.disjoint_left.mpr ?_⟩
    intro x hx hx'
    have hk := (hi.high hx).trans (deg_subset Finset.inter_subset_right x)
    exact absurd (hk.trans (patchLabel_degree O E e hx')) (by decide)
  · intro x hx
    rw [deg_union hd.symm,deg_del_inc E U x]
    exact Nat.add_le_add_left (hcount _ hx) _

lemma deg_single (e : Finset α) (x : α) : deg {e} x = if x ∈ e then 1 else 0 := by
  by_cases h : x ∈ e
  · rw [if_pos h,deg,Finset.filter_true_of_mem (by simpa using h),Finset.card_singleton]
  · simp [deg,h]

lemma deg_two (he : e ≠ f) (x : α) :
    deg {e,f} x = (if x ∈ e then 1 else 0) + (if x ∈ f then 1 else 0) := by
  simpa only [Finset.singleton_union,deg_single] using
    deg_union (show Disjoint ({e} : Family α) {f} by simpa) x

end Liu757

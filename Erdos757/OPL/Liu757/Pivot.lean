module

public import OPL.Liu757.Front

@[expose] public section

/-!
# Joining two exterior demands by a fresh pivot
Use the old interior point x itself as the fresh point; no assumption
on the size of the ground type and no new embedding are needed.  The
two exterior sets are allowed to overlap.  If they coincide, the failure
of a simultaneous hit is already excluded by individual availability.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


def shift (U f : Finset α) (x : α) : Finset α := insert x (f \ U)

def pivot (U e f : Finset α) (x : α) : Family α := {e,shift U f x}

lemma shift_out (f : Finset α) (hx : x ∈ U) : shift U f x \ U = f \ U := by
  ext z
  simp only [shift,Finset.mem_insert,Finset.mem_sdiff]
  grind

lemma shift_size (hf : Front E U f y) (hx : x ∈ U) :
    (shift U f x).card = f.card := by
  rw [shift,Finset.card_insert_of_notMem (by simp [hx])]
  have hk := Finset.card_sdiff_add_card_inter f U
  rw [hf.one,Finset.card_singleton] at hk
  exact hk

lemma pivot_disj (he : Front E U e x) (f : Finset α) :
    Disjoint (pivot U e f x) (del E U) := by
  apply Finset.disjoint_left.mpr
  intro g hg hg'
  have hxe : x ∈ g := by
    rcases Finset.mem_insert.mp hg with rfl|hh
    · exact he.both.1
    rw [Finset.mem_singleton.mp hh]
    exact Finset.mem_insert_self ..
  exact Finset.disjoint_left.mp (mem_del.mp hg').2 hxe he.both.2

lemma pivot_same (he : Front E U e x) (f : Finset α) :
    ∀ i ∈ pivot U e f x, ∀ j ∈ pivot U e f x, ¬Disjoint i j := by
  have hx : ∀ i ∈ pivot U e f x, x ∈ i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hh
    · exact he.both.1
    rw [Finset.mem_singleton.mp hh]
    exact Finset.mem_insert_self ..
  exact fun i hi j hj => Finset.not_disjoint_iff.mpr ⟨x,hx _ hi,hx _ hj⟩

lemma pivot_space (he : Front E U e x) (hf : Front E U f y) :
    verts (pivot U e f x) ⊆ (verts E \ U) ∪ {x} := by
  intro z hzv
  obtain ⟨g,hg,hz⟩ := mem_verts.mp hzv
  rcases Finset.mem_insert.mp hg with rfl|hg
  · by_cases hz' : z ∈ U
    · exact Finset.mem_union_right _ (he.one ▸ Finset.mem_inter.mpr ⟨hz,hz'⟩)
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨subset_verts he.live hz,hz'⟩)
  rw [Finset.mem_singleton.mp hg] at hz
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  exact Finset.mem_union_left _
    (Finset.sdiff_subset_sdiff (subset_verts hf.live) (Finset.Subset.refl _) hz)

lemma pivot_patch (h : Challenge O E) (hu : U ⊆ verts E) (hsize : 3 ≤ (Inc E U).card)
    (he : Front E U e x) (hf : Front E U f y) (hh : e \ U ≠ f \ U) :
    Amend O E (patchLabel O E U e) (del E U ∪ pivot U e f x) U ∧
    (verts (del E U ∪ pivot U e f x)).card + U.card ≤ (verts E).card + 1 := by
  have hx := he.both.2
  have hne : e ≠ shift U f x := fun eq => hh (eq ▸ shift_out f hx)
  have hne' : e ≠ f := fun eq => hh (by rw [eq])
  have hw := patch_size hu (pivot_space he hf)
  rw [Finset.card_singleton] at hw
  have hu' := Finset.card_pos.mpr (show U.Nonempty from ⟨_,hx⟩)
  refine ⟨h.admiss.patch he.live ?_ ?_ (pivot_disj he f) ?_ (by omega) ?_,hw⟩
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact h.piece.clean _ he.live
    rw [Finset.mem_singleton.mp hg]
    exact ⟨x,Finset.mem_insert_self ..⟩
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact h.admiss.size _ he.live
    rw [Finset.mem_singleton.mp hg,shift_size hf hx]
    exact h.admiss.size _ hf.live
  · rw [pivot,Finset.card_pair hne]
    exact hsize
  · intro z hz
    have hs : ({e,f} : Family α) ⊆ Inc E U :=
      Finset.insert_subset he.inc (Finset.singleton_subset_iff.mpr hf.inc)
    apply le_trans _ (deg_subset hs z)
    have hz' : z ≠ x := fun eq => hz (eq ▸ hx)
    rw [pivot,deg_two hne,deg_two hne']
    simp [shift,hz,hz']

lemma pivot_cost (h : Challenge O E) (he : Front E U e x) (hf : Front E U f y)
    (hh : e \ U ≠ f \ U) :
    toll (patchLabel O E U e) (pivot U e f x) U ≤ 6 + (bonus O (Inc E U) : ℤ) := by
  have hx := he.both.2
  have hne : e ≠ shift U f x := fun eq => hh (eq ▸ shift_out f hx)
  have hne' : e ≠ f := fun eq => hh (by rw [eq])
  have hb := bonus_mono O (Finset.insert_subset he.inc (Finset.singleton_subset_iff.mpr hf.inc))
  rw [bonus,Finset.sum_insert (by simpa),Finset.sum_singleton] at hb
  have hg : fee (patchLabel O E U e) e = fee O e := by simp [fee,patchLabel]
  obtain ⟨hec,he1,he2⟩ := he.sizes h
  obtain ⟨hfc,hf1,hf2⟩ := hf.sizes h
  rw [pivot,toll_two _ _ hne,hg,shift_out f hx]
  have hl : fee (patchLabel O E U e) (shift U f x) ≤ fee O f + 1 := by
    unfold fee
    rw [shift_size hf hx]
    split_ifs <;> decide
  unfold prem at hb
  have ha := fee_range O e
  have hd := fee_range O f
  omega

lemma pivot_cover (h : IsTransversal (pivot U e f x) T) (hd : Disjoint T U)
    (hx : x ∈ U) : IsTransversal {e \ U,f \ U} T := by
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl|hg
  · obtain ⟨z,hz⟩ := h e (Finset.mem_insert_self ..)
    obtain ⟨hz,hzt⟩ := Finset.mem_inter.mp hz
    exact ⟨z,Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz,Finset.disjoint_left.mp hd hzt⟩,hzt⟩⟩
  rw [Finset.mem_singleton.mp hg]
  obtain ⟨z,hz⟩ := h (shift U f x) (by simp [pivot])
  obtain ⟨hz,hzt⟩ := Finset.mem_inter.mp hz
  exact ⟨z,Finset.mem_inter.mpr ⟨(Finset.mem_insert.mp hz).resolve_left
    (fun eq => Finset.disjoint_left.mp hd hzt (eq ▸ hx)),hzt⟩⟩

lemma pivot_need (he : Front E U e x) (hp : Can (del E U) {e \ U})
    (hp' : Can (del E U) {f \ U}) (hn : ¬Can (del E U) {e \ U,f \ U}) :
    ¬ Can (del E U) (pivot U e f x) ∧
      ∀ g ∈ pivot U e f x, Can (del E U) ((pivot U e f x).erase g) := by
  constructor
  · rintro ⟨T,ht,hp⟩
    exact hn ⟨T,ht,pivot_cover hp ((verts_del_disjoint ..).mono_left ht.sub) he.both.2⟩
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl|hg
  · obtain ⟨T,ht,z,hz⟩ := can_single.mp hp'
    obtain ⟨hz,hzt⟩ := Finset.mem_inter.mp hz
    refine ⟨T,ht,?_⟩
    intro i hi
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    rw [Finset.mem_singleton.mp ((Finset.mem_insert.mp hi).resolve_left hne)]
    exact ⟨z,Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hz,hzt⟩⟩
  rw [Finset.mem_singleton.mp hg]
  obtain ⟨T,ht,z,hz⟩ := can_single.mp hp
  obtain ⟨hz,hzt⟩ := Finset.mem_inter.mp hz
  refine ⟨T,ht,?_⟩
  intro i hi
  obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
  rw [(Finset.mem_insert.mp hi).resolve_right (by simpa using hne)]
  exact ⟨z,Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hz).1,hzt⟩⟩

end Liu757

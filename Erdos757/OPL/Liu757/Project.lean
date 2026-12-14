module

public import OPL.Liu757.Fourth

@[expose] public section

/-!
# Critical quotients obtained by identifying incompatible points
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



def project (f : α → α) (E : Family α) : Family α := E.image (Finset.image f)

lemma project_verts (f : α → α) (E : Family α) : verts (project f E) = (verts E).image f := by
  ext y
  constructor
  · intro hy
    obtain ⟨e,he,hyy⟩ := mem_verts.mp hy
    obtain ⟨e',he',rfl⟩ := Finset.mem_image.mp he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hyy
    exact Finset.mem_image_of_mem f (subset_verts he' hx)
  intro hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨e,he,hxe⟩ := mem_verts.mp hx
  exact subset_verts (Finset.mem_image_of_mem (Finset.image f) he) (Finset.mem_image_of_mem _ hxe)

lemma project_clean (f : α → α) (h : Clean E) : Clean (project f E) := by
  intro g hg
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hg
  exact (h _ he).image _

lemma project_trans (f : α → α) (h : IsTransversal E T) :
    IsTransversal (project f E) (T.image f) := by
  intro g hg
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨x,hx⟩ := h _ he
  obtain ⟨hx,ht⟩ := Finset.mem_inter.mp hx
  exact ⟨_,Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem f hx,Finset.mem_image_of_mem _ ht⟩⟩

lemma project_tau (f : α → α) (h : Clean E) : τ (project f E) ≤ τ E := by
  obtain ⟨T,hT⟩ := h.opt
  exact (tau_le (project_trans f hT.1)).trans (Finset.card_image_le.trans_eq hT.2)

lemma project_joined (f : α → α) (hj : Joined E) : Joined (project f E) := by
  intro F hs hn hne hd
  let A := E.filter (fun e => e.image f ∈ F)
  obtain ⟨g,hg⟩ := hn
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp (hs hg)
  obtain ⟨g',hg'⟩ := hne
  obtain ⟨hg',hng⟩ := Finset.mem_sdiff.mp hg'
  obtain ⟨e',he',rfl⟩ := Finset.mem_image.mp hg'
  have hA : A.Nonempty := ⟨e,Finset.mem_filter.mpr ⟨he,hg⟩⟩
  have hB : (E \ A).Nonempty :=
    ⟨e',Finset.mem_sdiff.mpr ⟨he',fun ha => hng (Finset.mem_filter.mp ha).2⟩⟩
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp (hj A (Finset.filter_subset ..) hA hB)
  obtain ⟨a,ha,hax⟩ := mem_verts.mp hx
  obtain ⟨b,hb,hbx⟩ := mem_verts.mp hx'
  obtain ⟨hb,hb'⟩ := Finset.mem_sdiff.mp hb
  exact Finset.disjoint_left.mp hd (subset_verts (Finset.mem_filter.mp ha).2
    (Finset.mem_image_of_mem f hax)) (subset_verts (Finset.mem_sdiff.mpr
    ⟨Finset.mem_image_of_mem (Finset.image f) hb,
      fun h => hb' (Finset.mem_filter.mpr ⟨hb,h⟩)⟩) (Finset.mem_image_of_mem _ hbx))

lemma project_save (f : α → α) (h : Piece E) (he : e ∈ E) :
    τ (project f (E.erase e)) < τ E :=
  (project_tau f (h.clean.mono (Finset.erase_subset _ _))).trans_lt (h.crit _ he)

lemma project_piece (f : α → α) (h : Piece E) (ht : τ E ≤ τ (project f E)) :
    Piece (project f E) := by
  refine ⟨h.ne.image _,project_clean _ h.clean,?_,project_joined _ h.joined⟩
  intro g hg
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hg
  refine lt_of_le_of_lt ((project_clean f (h.clean.mono (Finset.erase_subset e E))).tau_mono ?_)
    ((project_save f h he).trans_le ht)
  intro g hg
  obtain ⟨hn,hg⟩ := Finset.mem_erase.mp hg
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hg
  exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨by rintro rfl;contradiction,ha⟩)

lemma project_inj (f : α → α) (h : Piece E) (ht : τ E ≤ τ (project f E)) :
    Set.InjOn (Finset.image f) (E : Set (Finset α)) := by
  intro e he g hg hfg
  by_contra hn
  refine (project_save f h he).not_ge
    (ht.trans ((project_clean _ (h.clean.mono (Finset.erase_subset _ _))).tau_mono ?_))
  intro a ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  by_cases hbe : b = e
  · rw [hbe,hfg]
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hn,hg⟩)
  exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hbe,hb⟩)

def fuse (x y z : α) : α := if z = x then y else z

lemma fuse_apply (x y : α) : fuse x y x = y := by simp [fuse]
lemma fuse_other (hn : z ≠ x) : fuse x y z = z := by simp [fuse,hn]

lemma fuse_same (hx : x ∉ e) : e.image (fuse x y) = e := by
  calc
    e.image (fuse x y) = e.image id := Finset.image_congr (fun z hz =>
      fuse_other (fun h => hx (h ▸ hz)))
    _ = e := Finset.image_id

lemma fuse_add (hx : x ∈ e) : e.image (fuse x y) = insert y (e.erase x) := by
  have hs := Finset.image_insert (f:=fuse x y) (s:=e.erase x) (a:=x)
  rwa [Finset.insert_erase hx,fuse_apply,fuse_same (Finset.notMem_erase _ _)] at hs

theorem fuse_tau (h : Clean E) (hn : ¬Compatible E x y) :
    τ (project (fuse x y) E) = τ E := by
  refine (project_tau _ h).antisymm ?_
  obtain ⟨T,hT⟩ := (project_clean (fuse x y) h).opt
  by_cases hy : y ∈ T
  · have hh : IsTransversal E (insert x T) := by
      intro e he
      by_cases hx : x ∈ e
      · exact ⟨_,Finset.mem_inter.mpr ⟨hx,Finset.mem_insert_self ..⟩⟩
      have hc := hT.1 _ (Finset.mem_image_of_mem (Finset.image (fuse x y)) he)
      rw [fuse_same hx] at hc
      exact (enlarge (E:={e}) (by simpa [IsTransversal]) (Finset.subset_insert x T)) _
        (Finset.mem_singleton_self _)
    have hc := tau_le hh
    have hk := Finset.card_insert_le x T
    by_contra! hlt
    exact hn ⟨_,⟨hh,by have := hT.2;omega⟩,Finset.mem_insert_self ..,Finset.mem_insert_of_mem hy⟩
  have hh : IsTransversal E T := by
    intro e he
    obtain ⟨z,hz⟩ := hT.1 _ (Finset.mem_image_of_mem (Finset.image (fuse x y)) he)
    obtain ⟨hz,hz'⟩ := Finset.mem_inter.mp hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    have hw' : w ≠ x := by rintro rfl;rw [fuse_apply] at hz';contradiction
    rw [fuse_other hw'] at hz'
    exact ⟨_,Finset.mem_inter.mpr ⟨hw,hz'⟩⟩
  exact (tau_le hh).trans_eq hT.2

end Liu757

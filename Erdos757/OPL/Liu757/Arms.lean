module

public import OPL.Liu757.Sprout

@[expose] public section

/-!
# The three external arms of a circuit are ordinary and individually rooted
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma deg_split (hs : C ⊆ E) (v : α) : deg C v + deg (E \ C) v = deg E v := by
  rw [←deg_union Finset.disjoint_sdiff,Finset.union_sdiff_of_subset hs]

lemma del_cut (hs : C ⊆ E) (v : α) :
    del C {v} ∪ del (E \ C) {v} = del E {v} := by
  ext e
  simp only [Finset.mem_union,mem_del,Finset.mem_sdiff]
  exact ⟨fun he => he.elim (fun h => ⟨hs h.1,h.2⟩) (fun h => ⟨h.1.1,h.2⟩),
    fun ⟨he,hh⟩ => or_iff_not_imp_left.mpr (fun hn => ⟨⟨he,fun h => hn ⟨h,hh⟩⟩,hh⟩)⟩

namespace Ribbon
variable (h : Ribbon O E Q Z C)
include h

lemma stem (hx : x ∈ endsC C) : ∃ e, Pendant (E \ C) e x := by
  obtain ⟨hx,hc⟩ := mem_endsC.mp hx
  have := deg_split h.sub x
  rw [hc,h.total_degree hx] at this
  exact pendant_iff.mpr (by omega)

lemma end_of (he : e ∈ E \ C) (hx : x ∈ e) (hc : x ∈ verts C) : x ∈ endsC C := by
  have hd := deg_split h.sub x
  have := deg_pos (subset_verts he hx)
  have := h.low hc
  rw [h.total_degree hc] at hd
  exact mem_endsC.mpr ⟨hc,by omega⟩

lemma ordinary (he : e ∈ E \ C) (hx : x ∈ e) (hc : x ∈ verts C) : e ∈ O :=
  (h.calm hc).ordinary (mem_fan.mpr ⟨(Finset.mem_sdiff.mp he).1,hx⟩)

lemma protrudes (he : e ∈ E \ C) (hx : x ∈ e) (hc : x ∈ verts C) : ¬ e ⊆ verts C := by
  intro hn
  have hh := h.gap (Finset.insert_subset (Finset.mem_inter.mpr
    ⟨(Finset.mem_sdiff.mp he).1,h.ordinary he hx hc⟩) h.circ.sub) (Finset.insert_nonempty e C)
  have hu : verts (insert e C) = verts C := by
    apply Finset.Subset.antisymm _ (verts_mono (Finset.subset_insert ..))
    intro u hu
    obtain ⟨f,hf,huf⟩ := mem_verts.mp hu
    rcases Finset.mem_insert.mp hf with rfl|hf
    · exact hn huf
    exact subset_verts hf huf
  rw [hu,Finset.card_insert_of_notMem (Finset.mem_sdiff.mp he).2,h.exact] at hh
  omega

lemma misses (he : e ∈ E \ C) (hx : x ∈ e) (hc : x ∈ verts C) : ¬ endsC C ⊆ e := by
  intro hh
  have h3 := h.lin.card3 _ (Finset.mem_inter.mpr
    ⟨(Finset.mem_sdiff.mp he).1,h.ordinary he hx hc⟩)
  have hq := Finset.eq_of_subset_of_card_le hh (by rw [h3,h.three])
  exact h.protrudes he hx hc (hq ▸ (Finset.filter_subset .. : endsC C ⊆ verts C))

lemma no_double (he : e ∈ E \ C) (hx : x ∈ e) (hc : x ∈ verts C) :
    (e ∩ verts C).card = 1 := by
  obtain ⟨d,hd,hne⟩ := Finset.not_subset.mp (h.misses he hx hc)
  obtain ⟨f,hf⟩ := h.stem hd
  have hcx := h.end_of he hx hc
  obtain ⟨g,hg⟩ := h.stem hcx
  have hfx : x ∉ f := fun hh => hne
    ((hg.only hf.edge hh).trans (hg.only he hx).symm ▸ hf.tip)
  have hfn : (del (E \ C) {x}).Nonempty := ⟨f,mem_del.mpr ⟨hf.edge,by simpa using hfx⟩⟩
  have hse : Disjoint (del C {x}) (del (E \ C) {x}) :=
    Finset.disjoint_sdiff.mono (del_subset ..) (del_subset ..)
  have hk : Piece (del C {x} ∪ del (E \ C) {x}) :=
    (del_cut h.sub x).symm ▸ (h.calm hc).unit
  have hh := hk.two_cut hse ((h.planted hc).live h.large) hfn
  have hm : verts (del C {x}) ∩ verts (del (E \ C) {x}) ⊆ endsC C \ (e ∩ verts C) := by
    intro i hi
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hi
    obtain ⟨l,hl,hli⟩ := mem_verts.mp hj
    obtain ⟨hl,hxl⟩ := mem_del.mp hl
    have hu := h.end_of hl hli (verts_mono (del_subset ..) hi)
    refine Finset.mem_sdiff.mpr ⟨hu,fun hh => ?_⟩
    obtain ⟨m,hmi⟩ := h.stem hu
    have heq := (hmi.only hl hli).trans (hmi.only he (Finset.mem_inter.mp hh).1).symm
    exact Finset.disjoint_singleton_right.mp hxl (heq ▸ hx)
  have := Finset.card_le_card hm
  have hs : e ∩ verts C ⊆ endsC C := fun _ hh =>
    h.end_of he (Finset.mem_inter.mp hh).1 (Finset.mem_inter.mp hh).2
  have := Finset.card_sdiff_add_card_eq_card hs
  have := Finset.card_pos.mpr (show (e ∩ verts C).Nonempty from ⟨x,Finset.mem_inter.mpr ⟨hx,hc⟩⟩)
  have := h.three
  omega

end Ribbon
end Liu757

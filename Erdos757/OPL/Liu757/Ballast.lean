module

public import OPL.Liu757.SparseJoin

@[expose] public section

/-!
# Adding two crossing rows at one new name: the payment by proper subsets
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


lemma beyond_two (ha : InQ A) (hx : x ∈ verts D) (hy : y ∈ verts D)
    (hn : x ≠ y) (hw : x ∉ verts A) (ht : y ∉ verts A)
    (hc : D.card ≤ (D ∩ A).card + 2) (hs : (D ∩ A).Nonempty) : Secure D := by
  have he : Disjoint (verts (D ∩ A)) ({x,y} : Finset α) := by
    apply Finset.disjoint_right.mpr
    intro u hu hv
    have hv' : u ∈ verts A := verts_mono Finset.inter_subset_right hv
    rcases Finset.mem_insert.mp hu with h|h
    · exact hw (h ▸ hv')
    exact ht (Finset.mem_singleton.mp h ▸ hv')
  have hu := Finset.card_le_card (Finset.union_subset
    (show verts (D ∩ A) ⊆ verts D from verts_mono Finset.inter_subset_left)
    (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)))
  rw [Finset.card_union_of_disjoint he,Finset.card_pair hn] at hu
  have hi := ha.gap _ (show D ∩ A ⊆ A from Finset.inter_subset_right) hs
  refine ⟨by omega,?_⟩
  intro hv
  have hh := hv.size
  have hs' : D ∩ A ⊂ D := ⟨Finset.inter_subset_left,
    fun h => hw (verts_mono (h.trans Finset.inter_subset_right) hx)⟩
  have := hv.proper hs' (by omega)
  omega

lemma joined_two (ha : InQ A) (hb : InQ B) (hc : (verts A ∩ verts B).card ≤ 1)
    (hy : y ∈ verts D) (hn : y ∉ verts A) (hw : y ∉ verts B)
    (he : D.card ≤ (D ∩ A).card + (D ∩ B).card + 2)
    (hs : (D ∩ A).Nonempty) (ht : (D ∩ B).Nonempty) : Secure D := by
  have hu : verts (D ∩ A) ∪ verts (D ∩ B) ⊆ (verts D).erase y := by
    intro u hh
    rcases Finset.mem_union.mp hh with h|h
    · exact Finset.mem_erase.mpr ⟨fun hu => hn (hu ▸ verts_mono Finset.inter_subset_right h),
        verts_mono Finset.inter_subset_left h⟩
    exact Finset.mem_erase.mpr ⟨fun hu => hw (hu ▸ verts_mono Finset.inter_subset_right h),
        verts_mono Finset.inter_subset_left h⟩
  have hb' := Nat.add_le_add (Finset.card_le_card hu) ((Finset.card_le_card
    (Finset.inter_subset_inter (show verts (D ∩ A) ⊆ verts A from verts_mono Finset.inter_subset_right)
      (show verts (D ∩ B) ⊆ verts B from verts_mono Finset.inter_subset_right))).trans hc)
  rw [Finset.card_union_add_card_inter,Finset.card_erase_add_one hy] at hb'
  have h1 := ha.gap _ (show D ∩ A ⊆ A from Finset.inter_subset_right) hs
  have h2 := hb.gap _ (show D ∩ B ⊆ B from Finset.inter_subset_right) ht
  refine ⟨by omega,?_⟩
  intro hv
  have hh := hv.size
  by_cases lh : 2 ≤ (D ∩ A).card
  · have hs' : D ∩ A ⊂ D := ⟨Finset.inter_subset_left,
      fun h => hn (verts_mono (h.trans Finset.inter_subset_right) hy)⟩
    have := hv.proper hs' lh
    omega
  have hs' : D ∩ B ⊂ D := ⟨Finset.inter_subset_left,
    fun h => hw (verts_mono (h.trans Finset.inter_subset_right) hy)⟩
  have := hv.proper hs' (by omega)
  omega

end Liu757

module

public import OPL.Liu757.TriplePrice

@[expose] public section

/-!
# Replacing the part of a saving spent on a prescribed set of points
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


lemma restrict_cover (h : IsTransversal F T) (hs : verts F ⊆ W) :
    IsTransversal F (T ∩ W) :=
  enlarge h.inter_verts (Finset.inter_subset_inter (Finset.Subset.refl _) hs)

lemma repack_cover (h : IsTransversal (E \ D) T) (hD : IsTransversal D V)
    (hs : T ∩ W ∩ verts (E \ D) ⊆ V) :
    IsTransversal E ((T \ W) ∪ V) := by
  intro e he
  by_cases hd : e ∈ D
  · exact enlarge hD Finset.subset_union_right _ hd
  have he' := Finset.mem_sdiff.mpr ⟨he,hd⟩
  obtain ⟨z,hz⟩ := h e he'
  obtain ⟨hz,hzt⟩ := Finset.mem_inter.mp hz
  refine ⟨z,Finset.mem_inter.mpr ⟨hz,?_⟩⟩
  by_cases hw : z ∈ W
  · exact Finset.mem_union_right _ (hs (Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr ⟨hzt,hw⟩,subset_verts he' hz⟩))
  exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzt,hw⟩)

lemma repack_price (h : IsTransversal (E \ D) T) (hc : T.card + 1 = τ E)
    (hD : IsTransversal D V) (hs : T ∩ W ∩ verts (E \ D) ⊆ V) :
    (T ∩ W).card < V.card := by
  have hh := (tau_le (repack_cover h hD hs)).trans (Finset.card_union_le ..)
  have hk := Finset.card_sdiff_add_card_inter T W
  omega

lemma repack_min (h : Minimum E T) (hD : IsTransversal D V)
    (hs : T ∩ W ∩ verts (E \ D) ⊆ V) (hc : V.card ≤ (T ∩ W).card) :
    Minimum E ((T \ W) ∪ V) := by
  apply optimal (repack_cover (h.1.mono Finset.sdiff_subset) hD hs)
  apply le_trans (Finset.card_union_le ..)
  have hk := Finset.card_sdiff_add_card_inter T W
  rw [h.2] at hk
  omega

lemma peel_back (E : Family α) (U : Finset α) (F : Family α) :
    E \ (Inc E U ∪ F) = del E U \ F := by
  ext e
  simp only [Finset.mem_sdiff,Finset.mem_union,mem_inc,mem_del]
  tauto

lemma union_price (h : IsTransversal (E \ (Inc E I ∪ F)) T) (hc : T.card + 1 = τ E)
    (hi : IsTransversal (Inc E I) U) (hf : IsTransversal F V)
    (hd : Disjoint I W) (hs : T ∩ W ∩ verts (del E I \ F) ⊆ V) :
    (T ∩ I).card + (T ∩ W).card < U.card + V.card := by
  have hh : T ∩ (I ∪ W) ∩ verts (E \ (Inc E I ∪ F)) ⊆ U ∪ V := by
    rw [peel_back]
    intro x hx
    obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
    obtain ⟨ht,hw⟩ := Finset.mem_inter.mp hx
    have hn := Finset.disjoint_left.mp (verts_del_disjoint E I)
      (verts_mono Finset.sdiff_subset hx')
    exact Finset.mem_union_right _ (hs (Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr ⟨ht,(Finset.mem_union.mp hw).resolve_left hn⟩,hx'⟩))
  have hp := (repack_price h hc (hi.union hf) hh).trans_le (Finset.card_union_le ..)
  rw [Finset.inter_union_distrib_left,Finset.card_union_of_disjoint
    (hd.mono Finset.inter_subset_right Finset.inter_subset_right)] at hp
  exact hp

lemma failed_erase (h : Piece K) (he : e ∈ K)
    (hc : IsTransversal (K.erase e) T) (ht : (e ∩ T).Nonempty) :
    τ (K.erase e) < T.card := by
  have hk : IsTransversal K T := by
    intro f hf
    by_cases hh : f = e
    · exact hh ▸ ht
    exact hc _ (Finset.mem_erase.mpr ⟨hh,hf⟩)
  exact lt_of_lt_of_le (h.crit _ he) (tau_le hk)

lemma Frame.On.no_save {a : Frame α} (ha : a.On O E) (h : Piece E)
    (h₁ : credit E a.int = 1) (he : a.Extra E e x)
    (ht : Minimum (del E a.int) T) (hend : a.ext ⊆ T) (hhit : (e ∩ T).Nonempty) : False := by
  have hp := a.plain hend
  have hk : Pay (Inc E a.int) T ∅ 2 := by
    rw [he.row]
    apply hp.add_edge
    simpa using hhit
  have hh := hk.cost ht
  have hd := ha.drop (by omega) h
  omega

end Liu757

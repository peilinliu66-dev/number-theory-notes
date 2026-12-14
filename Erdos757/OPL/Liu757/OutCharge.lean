module

public import OPL.Liu757.OuterTight

@[expose] public section

/-!
# From two external arms to an upper bound on their joint cost
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Branch
variable (h : Branch O E Q Z C v x y e f g)
include h


lemma incident_max (hs : M ⊆ crown E C f g) (h1 : τ (backRows E C) + 2 ≤ τ M)
    (hr : Reduces M P) : f ∈ total P := by
  by_contra hn
  obtain ⟨T,ht⟩ := h.cleanB.opt
  have hu : IsTransversal (total P) (insert y T) := by
    intro d hd
    have hh := hs (hr.sub hd)
    rcases Finset.mem_insert.mp hh with rfl|hh
    · exact ⟨y,Finset.mem_inter.mpr ⟨h.rot.rot.ve,Finset.mem_insert_self ..⟩⟩
    rcases Finset.mem_union.mp hh with hb|hb
    · exact enlarge ht.1 (Finset.subset_insert ..) _ hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · contradiction
    rw [Finset.mem_singleton.mp hb]
    exact ⟨y,Finset.mem_inter.mpr ⟨h.g0.tip,Finset.mem_insert_self ..⟩⟩
  have hi := (tau_le hu).trans (Finset.card_insert_le ..)
  rw [hr.same,ht.2] at hi
  omega

lemma both_max (hs : M ⊆ crown E C f g) (h1 : τ (backRows E C) + 2 ≤ τ M)
    (hr : Reduces M P) : {f,g} ⊆ total P :=
  Finset.insert_subset (h.incident_max hs h1 hr) (Finset.singleton_subset_iff.mpr
    (h.swap.incident_max (by unfold crown paired;rw [Finset.pair_comm];exact hs) h1 hr))

lemma pair_room :
    verts (paired E C f g) ⊆ (verts E \ verts C) ∪ {x,y} := by
  intro u hu
  by_cases hc : u ∈ verts C
  · obtain ⟨d,hd,hu⟩ := mem_verts.mp hu
    exact Finset.mem_union_right _ ((h.edgeOnly hd hu hc).elim (fun hh => by simp [hh.1])
      (fun hh => by simp [hh.1]))
  exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨verts_mono h.pair_under.1 hu,hc⟩)

lemma pair_floor :
    backPrice O E C + 9 * ((τ (paired E C f g) : ℤ) - τ (backRows E C)) - 8 ≤
      pot (insert (endsC C) O) (paired E C f g) := by
  have hh := (Finset.card_le_card h.pair_room).trans (Finset.card_union_le ..)
  rw [Finset.card_pair h.xy] at hh
  have hu : Liu757.bill (insert (endsC C) O) (paired E C f g) =
      Liu757.bill O (backRows E C) + 4 := by
    rw [bill_unseen _ _ h.extra,paired,bill_add O h.pair_disj,h.pair_bill]
  unfold pot backPrice potOn
  omega

lemma cheap : τ (paired E C f g) ≤ τ (backRows E C) + 1 := by
  by_contra! hn
  obtain ⟨P,hr⟩ := h.pairclean.reduce
  have hu : paired E C f g ⊆ crown E C f g := Finset.subset_insert ..
  have ht : ArmTest O E Q Z C v x y e f g (paired E C f g) P := by
    refine ⟨h,Finset.Subset.refl _,hu,hr,?_⟩
    intro i hi
    have hh := Finset.mem_sdiff.mp hi
    exact h.both_max hu (by omega) hr ((Finset.mem_union.mp hh.1).resolve_left hh.2)
  have := ht.ceiling
  have := h.pair_floor
  have := h.exterior
  omega

lemma exact_pair : τ (paired E C f g) = τ (backRows E C) + 1 :=
  h.cheap.antisymm h.pair_more

lemma cheap_pair (hf : Can (backRows E C) {f}) (hg : Can (backRows E C) {g}) :
    backPrice O E C ≤ 0 := by
  obtain ⟨P,hr⟩ := h.pairclean.reduce
  have he : ∀ e ∈ ({f,g} : Family α), Can (backRows E C) (({f,g} : Family α).erase e) := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl|hh
    · rw [Finset.erase_insert (show d ∉ ({g} : Family α) by simp [h.rot.ef])];exact hg
    rw [Finset.mem_singleton.mp hh,Finset.pair_comm,
      Finset.erase_insert (show g ∉ ({f} : Family α) by simp [h.rot.ef.symm])]
    exact hf
  have ht : ArmTest O E Q Z C v x y e f g (paired E C f g) P := by
    refine ⟨h,Finset.Subset.refl _,Finset.subset_insert ..,hr,?_⟩
    intro i hi
    obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hi
    exact Reduces.must_use hr h.pairclean h.cannot he ((Finset.mem_union.mp hu).resolve_left hn)
  have := h.exact_pair
  have := h.pair_floor
  by_contra! hn
  have := (ht.narrow (by omega)).1
  omega

end Branch
end Liu757

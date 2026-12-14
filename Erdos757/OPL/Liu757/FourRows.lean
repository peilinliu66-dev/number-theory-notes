module

public import OPL.Liu757.MatchThree

@[expose] public section

/-!
# Three distinct representatives leave one unrestricted repeated request
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



lemma TightRules.quad (h : TightRules O B) (hc : (layout O B).card = 3)
    (hn : F.card = 4) (hs : ∀ e ∈ F, e.card ≤ 3)
    (hi : ∀ I ∈ layout O B, (pos F I).card = 3)
    (hd : ∀ e ∈ F, ¬Disjoint e (verts (layout O B))) : Can B F := by
  have ha := (chosen O B).1
  obtain ⟨ρ,hρ,hρ'⟩ := ha.reps (F:=F) (k:=3) (fun I hi' => (hi _ hi').ge)
    (fun e he => (Finset.card_le_card Finset.inter_subset_left).trans (hs e he)) (by decide)
  let D := (layout O B).attach.image ρ
  have hD : D ⊆ F := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact (mem_inc.mp (hρ' i)).1
  have hDc : D.card = 3 := by
    unfold D
    rw [Finset.card_image_of_injective _ hρ,Finset.card_attach,hc]
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp (show (F \ D).card = 1 by
    have := Finset.card_sdiff_add_card_eq_card hD;omega)
  have he' : e ∈ F := Finset.sdiff_subset (show e ∈ F \ D by simp [he])
  obtain ⟨w,hw,hw'⟩ := Finset.not_disjoint_iff.mp (hd _ he')
  obtain ⟨I,hI,hwI⟩ := mem_verts.mp hw'
  obtain ⟨J,K,hJK,hjk⟩ := Finset.card_eq_two.mp (show ((layout O B).erase I).card = 2 by
    have := Finset.card_erase_add_one hI;omega)
  obtain ⟨hJI,hJ⟩ := Finset.mem_erase.mp (show J ∈ (layout O B).erase I by simp [hjk])
  obtain ⟨hKI,hK⟩ := Finset.mem_erase.mp (show K ∈ (layout O B).erase I by simp [hjk])
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp (mem_inc.mp (hρ' ⟨I,hI⟩)).2
  obtain ⟨y,hy,hy'⟩ := Finset.not_disjoint_iff.mp (mem_inc.mp (hρ' ⟨J,hJ⟩)).2
  obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp (mem_inc.mp (hρ' ⟨K,hK⟩)).2
  obtain ⟨T,hT,hT'⟩ := h.double _ _ _ (chosen_scored hI) (chosen_scored hJ) (chosen_scored hK)
    (ha.disj hI hJ hJI.symm) (ha.disj hI hK hKI.symm) (ha.disj hJ hK hJK)
    w hwI x hx' y hy' z hz'
  refine ⟨T,hT,?_⟩
  intro g hg
  by_cases hk : g ∈ D
  · obtain ⟨⟨U,hU⟩,_,rfl⟩ := Finset.mem_image.mp hk
    by_cases hu : U = I
    · subst U;exact ⟨x,Finset.mem_inter.mpr ⟨hx,hT' (by simp)⟩⟩
    have hh : U ∈ ({J,K} : Family α) := hjk ▸ Finset.mem_erase.mpr ⟨hu,hU⟩
    rcases Finset.mem_insert.mp hh with rfl|hl
    · exact ⟨y,Finset.mem_inter.mpr ⟨hy,hT' (by simp)⟩⟩
    obtain rfl := Finset.mem_singleton.mp hl
    exact ⟨z,Finset.mem_inter.mpr ⟨hz,hT' (by simp)⟩⟩
  have hge : g = e := Finset.mem_singleton.mp (show g ∈ ({e} : Family α)
    from he ▸ Finset.mem_sdiff.mpr ⟨hg,hk⟩)
  subst g
  exact ⟨w,Finset.mem_inter.mpr ⟨hw,hT' (by simp)⟩⟩

end Liu757

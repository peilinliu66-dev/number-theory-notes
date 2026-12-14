module

public import OPL.Liu757.Degree

@[expose] public section

/-!
# A three-link deletion with only defective blocks is impossible
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



lemma ThreeRequests.represent (h : ThreeRequests O B)
    (hc : (layout O B).card = 3) (hn : F.card = 3)
    (hi : ∀ I ∈ layout O B, 2 ≤ (pos F I).card)
    (hh : ∀ g ∈ F, (g ∩ verts B).card ≤ 2) : Can B F := by
  have ha := (chosen O B).1
  obtain ⟨ρ,hρ,hρ'⟩ := ha.reps hi
    (fun e he => (Finset.card_le_card
      (Finset.inter_subset_inter (Finset.Subset.refl _) ha.sub)).trans (hh e he)) (by decide)
  let D := (layout O B).attach.image ρ
  have hD : D = F := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact (mem_inc.mp (hρ' i)).1
    · unfold D
      rw [Finset.card_image_of_injective _ hρ,Finset.card_attach,hc,hn]
  obtain ⟨I,J,K,hij,hik,hjk,heq⟩ := Finset.card_eq_three.mp hc
  have hi : I ∈ layout O B := by simp [heq]
  have hj : J ∈ layout O B := by simp [heq]
  have hk : K ∈ layout O B := by simp [heq]
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp (mem_inc.mp (hρ' ⟨I,hi⟩)).2
  obtain ⟨y,hy,hy'⟩ := Finset.not_disjoint_iff.mp (mem_inc.mp (hρ' ⟨J,hj⟩)).2
  obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp (mem_inc.mp (hρ' ⟨K,hk⟩)).2
  obtain ⟨T,hT,hT'⟩ := h.single _ _ _ (chosen_scored hi) (chosen_scored hj) (chosen_scored hk)
    (ha.disj hi hj hij) (ha.disj hi hk hik) (ha.disj hj hk hjk) _ hx' _ hy' _ hz'
  refine ⟨T,hT,?_⟩
  intro g hg
  obtain ⟨⟨U,hU⟩,_,rfl⟩ := Finset.mem_image.mp (show g ∈ D by rwa [hD])
  have hu : U = I ∨ U = J ∨ U = K := by simpa [heq] using hU
  rcases hu with rfl|rfl|rfl
  · exact ⟨x,Finset.mem_inter.mpr ⟨hx,hT' (by simp)⟩⟩
  · exact ⟨y,Finset.mem_inter.mpr ⟨hy,hT' (by simp)⟩⟩
  exact ⟨z,Finset.mem_inter.mpr ⟨hz,hT' (by simp)⟩⟩

lemma Piece.no_can (h : Piece E) (hs : B ⊂ E) : ¬ Can B (E \ B) := by
  obtain ⟨e,he,hne⟩ := (Finset.ssubset_iff_of_subset hs.1).mp hs
  obtain ⟨U,hU,hc,_⟩ := h.crit.saving h.clean he
  have hb : B ⊆ E.erase e := fun _ hg => Finset.mem_erase.mpr
    ⟨by rintro rfl;contradiction,hs.1 hg⟩
  have hu := tau_le (hU.1.mono hb)
  rintro ⟨T,hT,hcov⟩
  have ht : IsTransversal E T := by
    intro f hf
    by_cases h' : f ∈ B
    · exact hT.1 _ h'
    exact hcov _ (Finset.mem_sdiff.mpr ⟨hf,h'⟩)
  have := tau_le ht
  have := hT.2
  omega

lemma Sharp.intact_or_pc (h : Sharp O E) (hs : B ⊂ E) (hg : Good O B)
    (hd : (E \ B).card = 3) (hc : ∀ g ∈ E \ B, (g ∩ verts B).card ≤ 2) (hp : 2 ≤ pot O B) :
    PairCompatible B ∨ (0 ≤ excess O B ∧ ∃ I ∈ layout O B, Intact O B I) := by
  have h₁ := h.compact hs.1
  have h₂ := h.compressed_pay hs.1
  have h₃ := Finset.card_le_card (compact_subset E O B)
  have h₄ : (ports E B).card ≤ _ := at_most hc
  rcases hg.bound with hv|hv
  · right
    have h0 : 0 ≤ excess O B := by unfold excess at *;omega
    refine ⟨h0,?_⟩
    by_contra! hn
    have hl : L O B = (layout O B).card := by
      have hm : L O B = (layout O B).card * 1 := Finset.sum_const_nat
        (fun I hi => ((chosen_scored hi).cases.resolve_left (hn _ hi)).2)
      rwa [Nat.mul_one] at hm
    have hs' : excess O B ≠ 2 := by
      intro hh
      have hh' : 0 < L O B := by unfold excess at *;omega
      obtain ⟨I,hi⟩ := Finset.card_pos.mp (show 0 < (layout O B).card by omega)
      exact hn I hi ((hg.tight hh hh').intact I (chosen_scored hi))
    have he : 1 ≤ excess O B := by unfold excess at *;omega
    have hm : (layout O B).card = 3 := by unfold excess at *;omega
    exact h.piece.no_can hs ((hg.three he).represent hm hd
      (fun I hi => (Nat.add_le_add_right (chosen_scored hi).2 1).trans
        (h.third_head hs.1 hi)) hc)
  exact Or.inl hv.2.2

end Liu757

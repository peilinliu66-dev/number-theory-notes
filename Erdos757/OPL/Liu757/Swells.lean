module

public import OPL.Liu757.HighSeas

@[expose] public section

/-!
# Two bridges across disjoint rank-three spans save two units
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


lemma rail_joint (B : Family α) (h : T ⊆ U) (k : T ⊆ V) :
    railRank B (U ∪ V) + railRank B T ≤ railRank B U + railRank B V := by
  have := rail_mono B (Finset.subset_inter h k)
  have := rail_submod B U V
  omega

lemma rail_both (B : Family α) (h : T ⊆ U ∪ V) (k : W ⊆ U) (l : W ⊆ V) :
    railRank B T + railRank B W ≤ railRank B U + railRank B V := by
  have := rail_mono B h
  have := rail_joint B k l
  omega

namespace Jumper
variable (h : Jumper B U V F)
include h
lemma charge (hg : Jumper B W T G) (_hs : SpanWitness B I D)
    (_ht : SpanWitness B Z K)
    (hu : verts F ∩ arena I D = U) (hw : verts G ∩ arena I D = W)
    (he : verts F \ (arena I D ∪ arena Z K) = verts F \ (U ∪ V))
    (he' : verts G \ (arena I D ∪ arena Z K) = verts G \ (W ∪ T))
    (hne : U ≠ W) :
    ((verts F ∪ verts G) \ (arena I D ∪ arena Z K)).card + 2 ≤ (F ∪ G).card := by
  have hne' : F ≠ G := by rintro rfl;exact hne (hu.symm.trans hw)
  have H : F ∩ G ⊂ F ∨ F ∩ G ⊂ G := by
    by_cases hh : F ⊆ F ∩ G
    · exact Or.inr ⟨Finset.inter_subset_right,
        fun hi => hne' (Finset.Subset.antisymm (hh.trans Finset.inter_subset_right)
          (hi.trans Finset.inter_subset_left))⟩
    exact Or.inl ⟨Finset.inter_subset_left,hh⟩
  let X := arena I D ∪ arena Z K
  have hsub : verts (F ∩ G) \ X ⊆ (verts F \ X) ∩ (verts G \ X) :=
    Finset.subset_inter
      (Finset.sdiff_subset_sdiff (verts_mono Finset.inter_subset_left) (Finset.Subset.refl _))
      (Finset.sdiff_subset_sdiff (verts_mono Finset.inter_subset_right) (Finset.Subset.refl _))
  have hsmall : (F ∩ G).card ≤ (verts (F ∩ G) \ X).card := by
    rcases H with hh|hh
    · refine (h.split _ hh).trans (Finset.card_le_card ?_)
      intro j hj
      obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
      exact Finset.mem_sdiff.mpr ⟨hj,(Finset.mem_sdiff.mp
        (he.symm ▸ (Finset.mem_sdiff.mpr ⟨verts_mono Finset.inter_subset_left hj,hn⟩ :
          j ∈ verts F \ (U ∪ V)) : j ∈ verts F \ X)).2⟩
    refine (hg.split _ hh).trans (Finset.card_le_card ?_)
    intro j hj
    obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
    exact Finset.mem_sdiff.mpr ⟨hj,(Finset.mem_sdiff.mp
      (he'.symm ▸ (Finset.mem_sdiff.mpr ⟨verts_mono Finset.inter_subset_right hj,hn⟩ :
        j ∈ verts G \ (W ∪ T)) : j ∈ verts G \ X)).2⟩
  have hsat := hsmall.trans (Finset.card_le_card hsub)
  have h₁ : (verts F \ X).card + 1 = F.card := by unfold X;rw [he];exact h.spare
  have h₂ : (verts G \ X).card + 1 = G.card := by unfold X;rw [he'];exact hg.spare
  have h₃ := Finset.card_union_add_card_inter F G
  have h₄ := Finset.card_union_add_card_inter (verts F \ X) (verts G \ X)
  have heq : (verts F ∪ verts G) \ X = (verts F \ X) ∪ (verts G \ X) := by
    ext j;simp only [Finset.mem_sdiff,Finset.mem_union];tauto
  change ((verts F ∪ verts G) \ X).card + 2 ≤ _
  rw [heq]
  omega

lemma traverse (hr : Jumper B V U F) (hs : SpanWitness B I D) (ht : SpanWitness B Z K)
    (hu : U ⊆ I) (hv : V ⊆ Z) (hl : (arena I D ∩ arena Z K).card ≤ 1) :
    Disjoint F D ∧ Disjoint F K ∧ verts F ∩ arena I D = U ∧
      verts F \ (arena I D ∪ arena Z K) = verts F \ (U ∪ V) := by
  have hu' : U ⊆ arena I D := hu.trans Finset.subset_union_left
  have hv' : V ⊆ arena Z K := hv.trans Finset.subset_union_left
  have hn : ¬ U ⊆ arena Z K := by
    intro hh
    have hg := (Finset.card_le_card (Finset.subset_inter hu' hh)).trans hl
    rw [hr.two] at hg; contradiction
  have hn' : ¬ V ⊆ arena I D := by
    intro hh
    have hg := (Finset.card_le_card (Finset.subset_inter hh hv')).trans hl
    rw [h.two] at hg; contradiction
  obtain ⟨h₁,h₂⟩ := h.locked hs hu' hn'
  obtain ⟨h₃,h₄⟩ := hr.locked ht hv' hn
  refine ⟨h₁,h₃,h₂,?_⟩
  ext j
  rw [←h₂,←h₄]
  simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]
  tauto

lemma tension (hr : Jumper B V U F) (hg : Jumper B W T G) (hg' : Jumper B T W G)
    (hq : InQ B) (hu : U ⊆ I) (hv : V ⊆ Z) (hw : W ⊆ I) (ht : T ⊆ Z)
    (hne : U ≠ W) :
    railRank B (I ∪ Z) + 2 ≤ railRank B I + railRank B Z := by
  obtain ⟨D,hs⟩ := rail_exists B I
  obtain ⟨K,hp⟩ := rail_exists B Z
  by_cases hh : 2 ≤ (arena I D ∩ arena Z K).card
  · have hk := rail_both B
      (Finset.union_subset_union (show I ⊆ arena I D from Finset.subset_union_left)
        (show Z ⊆ arena Z K from Finset.subset_union_left))
      (Finset.inter_subset_left (s₁:=arena I D) (s₂:=arena Z K)) Finset.inter_subset_right
    have := rail_floor hq hh;have := hs.small;have := hp.small
    omega
  have hl : (arena I D ∩ arena Z K).card ≤ 1 := by omega
  obtain ⟨a,b,c,d⟩ := h.traverse hr hs hp hu hv hl
  obtain ⟨a',b',c',d'⟩ := hg.traverse hg' hs hp hw ht hl
  have hc := h.charge hg hs hp c c' d d' hne
  have hd : Disjoint D K := by
    apply Finset.disjoint_left.mpr
    intro e he hj
    have hi : e ⊆ arena I D ∩ arena Z K := Finset.subset_inter
      ((subset_verts he).trans Finset.subset_union_right)
      ((subset_verts hj).trans Finset.subset_union_right)
    have ht := (Finset.card_le_card hi).trans hl
    rw [hq.l3.card3 _ (hs.sub he)] at ht;contradiction
  have hd' : Disjoint (F ∪ G) (D ∪ K) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨a,b⟩,
      Finset.disjoint_union_right.mpr ⟨a',b'⟩⟩
  have hle := rail_le (Finset.union_subset (Finset.union_subset h.sub hg.sub)
    (Finset.union_subset hs.sub hp.sub)) (I ∪ Z)
  have him : I ∪ Z ∪ verts (F ∪ G ∪ (D ∪ K)) ⊆
      arena I D ∪ arena Z K ∪ ((verts F ∪ verts G) \ (arena I D ∪ arena Z K)) := by
    intro i hi
    rw [verts_union,verts_union,verts_union] at hi
    simp only [arena,Finset.mem_sdiff,Finset.mem_union] at hi ⊢
    tauto
  have hm := (Finset.card_le_card him).trans (Finset.card_union_le ..)
  have hn := Finset.card_union_le (arena I D) (arena Z K)
  rw [hs.value,hp.value]
  unfold rankBill at hle ⊢
  rw [Finset.card_union_of_disjoint hd',Finset.card_union_of_disjoint hd] at hle
  unfold arena at hn hm hc
  omega

end Jumper
end Liu757

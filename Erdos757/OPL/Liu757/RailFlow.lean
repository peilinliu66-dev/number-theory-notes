module

public import OPL.Liu757.RailJump

@[expose] public section

/-!
# Two successive obstructions force the common contracted plane, even across one coincidence
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Jumper

theorem transmit (hq : InQ B) (hf : Jumper B U V F) (hf' : Jumper B V U F)
    (hg : Jumper B W T G) (hg' : Jumper B T W G) (hs : SpanWitness B I D)
    (hu : U ⊆ arena I D) (hw : W ⊆ arena I D) (hne : U ≠ W)
    (hc : railRank B (V ∪ T) = 2)
    (hi : 2 < railRank B (U ∪ V)) (hj : 2 < railRank B (W ∪ T)) :
    V ∪ T ⊆ arena I D := by
  by_contra hn
  obtain ⟨K,ht⟩ := rail_exists B (V ∪ T)
  have hV := ht.pair_in hq hc hs hn Finset.subset_union_left hf.two
  have hT := ht.pair_in hq hc hs hn Finset.subset_union_right hg.two
  obtain ⟨h₁,h₂,h₃,_,h₄⟩ := hf.crossing hf' hs ht hu Finset.subset_union_left hV hc hi
  obtain ⟨h₅,h₆,h₇,_,h₈⟩ := hg.crossing hg' hs ht hw Finset.subset_union_right hT hc hj
  have hcost := hf.net hg hs ht h₃ h₇ h₄ h₈ hne
  have hF : Disjoint (F ∪ G) K := Finset.disjoint_union_left.mpr ⟨h₂,h₆⟩
  have hD : Disjoint (F ∪ G ∪ K) D := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨h₁,h₅⟩,ht.low hq hc hs hn⟩
  have hb : F ∪ G ∪ K ⊆ B := Finset.union_subset (Finset.union_subset hf.sub hg.sub) ht.sub
  have hh : F ∪ G ∪ K ⊆ D := by
    apply hs.engulf hb
    change (verts (F ∪ G ∪ K) \ arena I D).card ≤ _
    have hsub : verts (F ∪ G ∪ K) \ arena I D ⊆
        arena (V ∪ T) K ∪ ((verts F ∪ verts G) \ (arena I D ∪ arena (V ∪ T) K)) := by
      intro j h
      rw [verts_union,verts_union] at h
      unfold arena at h ⊢
      simp only [Finset.mem_sdiff,Finset.mem_union] at h ⊢
      tauto
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans ?_)
    rw [Finset.sdiff_eq_self_of_disjoint hD,Finset.card_union_of_disjoint hF,ht.twostat hc]
    omega
  exact hV (hf.out.trans ((verts_mono
    (show F ⊆ D from (Finset.subset_union_left.trans Finset.subset_union_left).trans hh)).trans
      Finset.subset_union_right))

end Jumper
end Liu757

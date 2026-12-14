module

public import OPL.Liu757.Crux

@[expose] public section

/-!
# A one-position surcharge per scored block, also for comparison graphs
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


lemma Sharp.surcharge (h : Sharp O E) (hs : B ∩ Q ⊆ E ∩ O)
    (hc : ∀ I, (pos B I).card ≤ (pos E I).card) :
    L Q B + (layout Q B).card + (pos B (verts B)).card ≤ (pos E (verts B)).card := by
  have hf : ∀ I ∈ layout Q B, credit B I + 1 + (pos B I).card ≤ (pos E I).card := by
    intro I hi
    have hk := h.strict ((chosen_scored hi).1.mono hs)
    have := (chosen_scored hi).2
    unfold credit at *
    omega
  have hp (A : Family α) : ∑ I ∈ layout Q B, (pos A I).card = (pos A (verts (layout Q B))).card :=
    pos_sum (chosen Q B).1.disj A
  have hl := Finset.sum_le_sum hf
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,
    hp B,hp E] at hl
  have hp (A : Family α) : (pos A (verts B \ verts (layout Q B))).card +
      (pos A (verts (layout Q B))).card = (pos A (verts B)).card := by
    rw [← pos_add _ Finset.sdiff_disjoint,Finset.sdiff_union_of_subset (chosen Q B).1.sub]
  have := hp B;have := hp E;have := hc (verts B \ verts (layout Q B))
  unfold L score
  omega

namespace Crux
variable (h : Crux O E e f U B P)
include h

lemma excess : (pos B (verts B)).card + 2 ≤ (pos E (verts B)).card := by
  have hi : U ⊆ f ∩ verts B := Finset.subset_inter h.right (subset_verts h.paid)
  have := Finset.card_le_card hi
  rw [h.size] at this
  have := h.pay h.small (verts B)
  omega

lemma intact : fee O f = 2 ∧ pot O B = 2 ∧
    (pos E (verts B)).card = (pos B (verts B)).card + 2 := by
  have hh := h.lower
  have hc := h.excess
  have hf := (fee_range O f).1
  have hl := h.sharp.surcharge ((Finset.inter_subset_inter h.small (Finset.Subset.refl O)).trans
    h.regular) (fun I => le_trans (Nat.le_add_right _ _) (h.pay h.small I))
  unfold norm at hh
  rcases (h.good h.small h.base).bound with hp|⟨hp,_,_⟩
  · unfold Liu757.excess at hp
    have hn : (layout O B).Nonempty := by
      by_contra! hx
      have hz : L O B = 0 := by simp [L,hx,score]
      omega
    have := Finset.card_pos.mpr hn
    omega
  omega

lemma collar : f ∩ verts B = U := by
  have hi : U ⊆ f ∩ verts B := Finset.subset_inter h.right (subset_verts h.paid)
  refine (Finset.eq_of_subset_of_card_le hi ?_).symm
  have := h.pay h.small (verts B)
  have := h.intact.2.2
  rw [h.size];omega

lemma toShoot : ∃ x, Shoot B U f x := by
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (show (f \ U).card = 1 by
    have := Finset.card_sdiff_add_card_eq_card h.right
    rw [h.size,h.triple] at this
    omega)
  obtain ⟨hx',hn⟩ := Finset.mem_sdiff.mp (show x ∈ f \ U by simp [hx])
  refine ⟨x,h.base,h.paid,h.size,?_,fun hv => hn ?_⟩
  · have hh := Finset.sdiff_union_of_subset h.right
    rwa [hx,Finset.singleton_union,eq_comm] at hh
  rw [←h.collar];exact Finset.mem_inter.mpr ⟨hx',hv⟩

end Crux
end Liu757

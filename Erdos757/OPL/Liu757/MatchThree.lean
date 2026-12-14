module

public import OPL.Liu757.Pressure

@[expose] public section

/-!
# A simultaneous choice of one distinct exterior row per block
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



lemma Layout.reps (ha : Layout O B A) (hc : ∀ I ∈ A, k ≤ (pos F I).card)
    (hf : ∀ g ∈ F, (g ∩ verts A).card ≤ k) (hk : 0 < k) :
    ∃ f : ↥A → Finset α, Function.Injective f ∧ ∀ I, f I ∈ Inc F I.val := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun I : ↥A => Inc F I.val)).mp
  intro S
  let Q := S.image Subtype.val
  have hQ : Q ⊆ A := by
    intro I hi
    obtain ⟨J,_,rfl⟩ := Finset.mem_image.mp hi
    exact J.property
  have hq : Q.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hx := Finset.sum_le_sum (s:=Q) (fun I hi => hc I (hQ hi))
  rw [Finset.sum_const, smul_eq_mul, hq] at hx
  have hh : S.card * k ≤ (pos F (verts Q)).card := hx.trans_eq (pos_sum (ha.mono hQ).disj F)
  rw [←pos_inc] at hh
  have hm : Inc F (verts Q) ⊆ S.biUnion (fun I => Inc F I.val) := by
    intro g hg
    obtain ⟨hgf,ht⟩ := mem_inc.mp hg
    obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp ht
    obtain ⟨I,hi,hxi⟩ := mem_verts.mp hx'
    obtain ⟨J,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_biUnion.mpr ⟨J,hj,mem_inc.mpr ⟨hgf,Finset.not_disjoint_iff.mpr ⟨x,hx,hxi⟩⟩⟩
  apply (Nat.le_of_mul_le_mul_right _ hk)
  exact hh.trans ((at_most (fun g hg => (Finset.card_le_card
    (Finset.inter_subset_inter (Finset.Subset.refl _) (verts_mono hQ))).trans
      (hf _ (mem_inc.mp hg).1))).trans (Nat.mul_le_mul_right k (Finset.card_le_card hm)))

end Liu757

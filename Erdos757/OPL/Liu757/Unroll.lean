module

public import OPL.Liu757.FoldSeven

@[expose] public section

/-!
# Undoing an arm insertion on exactly seven points
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Folds
variable {ρ : Fin 7 → α} {t : Finset (Fin 7)}

def extend7 (ρ : Fin 7 → α) (y z : α) (i : Fin 9) : α :=
  if h : i.val < 7 then ρ ⟨i.val,h⟩ else if i = 7 then y else z

omit [DecidableEq α] in
lemma yes7 : extend7 ρ y z 7 = y := by simp [extend7]
omit [DecidableEq α] in
lemma yes8 : extend7 ρ y z 8 = z := by simp [extend7]
omit [DecidableEq α] in
lemma extinc : extend7 ρ y z ∘ inc7 = ρ := by
  ext i
  simp [extend7,inc7,i.isLt]

omit [DecidableEq α] in
lemma inj7 (hi : Function.Injective ρ) (hy : ∀ i, ρ i ≠ y)
    (hz : ∀ i, ρ i ≠ z) (hn : y ≠ z) : Function.Injective (extend7 ρ y z) := by
  intro i j h
  unfold extend7 at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7
  · exact Fin.ext (congrArg (fun a : Fin 7 => a.val) (hi h))
  · exact False.elim (hy _ h)
  · exact False.elim (hz _ h)
  · exact False.elim (hy _ h.symm)
  · omega
  · exact False.elim (hn h)
  · exact False.elim (hz _ h.symm)
  · exact False.elim (hn h.symm)
  omega

lemma arm_name (hi : Function.Injective ρ) (ht : t ∈ f7)
    (hh : I ⊆ t.image ρ) (hs : I.card = 2) :
    ∃ i ∈ t, I = (t.erase i).image ρ := by
  obtain ⟨r,hr,he⟩ := name_pre hh
  rw [he,Finset.card_image_of_injective _ hi] at hs
  have hc := (sizes t ht).1
  have hne : (t \ r).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_sdiff_add_card_eq_card hr
    omega)
  obtain ⟨i,hi⟩ := hne
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
  have hri : r = t.erase i :=
    Finset.eq_of_subset_of_card_le (fun j hj =>
      Finset.mem_erase.mpr ⟨fun he => hn (he ▸ hj),hr hj⟩)
      (by have := Finset.card_erase_add_one hi;omega)
  exact ⟨i,hi,by rw [← hri];exact he⟩
end Folds

namespace Dart
open Folds
variable (h : Dart O E e x y z f g T) {ρ : Fin 7 → α} {t : Finset (Fin 7)}
include h

lemma exactly (hi : Function.Injective ρ) (ht : t ∈ f7) (he : T = t.image ρ)
    (hd : del E e = printRows ρ (f7.erase t)) : sleeve f g y z = T := by
  obtain ⟨_,hc,hv⟩ := Folds.sizes t ht
  have hv' : verts (del E e) = Finset.univ.image ρ := by rw [hd,verts_print,hv]
  have hn : 2 ≤ τ (del E e) := by
    have hp := h.cost
    have hb := bill_lower O (del E e)
    have hc' : (del E e).card = 4 := by rw [hd,print_card hi,hc]
    unfold pot potOn at hp
    rw [hv',Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin] at hp
    omega
  refine Finset.Subset.antisymm ?_ h.sub
  intro a ha
  have hu := h.kept ha
  rw [hv'] at hu
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  rw [he]
  by_contra hk
  obtain ⟨j,hj⟩ := opposite t ht i (fun hm => hk (Finset.mem_image_of_mem _ hm))
  have hR : IsTransversal (del E e) (({i,j} : Finset (Fin 7)).image ρ) :=
    hd.symm ▸ print_hit ρ hj
  exact h.unpaid ha ⟨_,optimal hR (Finset.card_image_le.trans
    ((Finset.card_insert_le ..).trans (by rw [Finset.card_singleton];exact hn))),
    Finset.mem_image_of_mem _ (Finset.mem_insert_self ..)⟩
end Dart
end Liu757

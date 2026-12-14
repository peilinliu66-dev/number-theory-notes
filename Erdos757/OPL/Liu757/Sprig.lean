module

public import OPL.Liu757.Fold

@[expose] public section

/-!
# The brush forced by a hard pair after unmarking
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}

structure Sprig (O E Q : Family α) (Z : Finset α) (a : Frame α) (e f : Finset α) (x y z : α) :
    Prop extends Fold O E Q Z a e f x y where
  toe : z ∈ a.int
  toe_x : z ≠ x
  toe_y : z ≠ y
  bar : {z,x,y} ∈ a.rows

lemma Fold.leaf (h : Fold O E Q Z a e f x y) : ∃ z, Sprig O E Q Z a e f x y z := by
  obtain ⟨hu,⟨g,hg,hx,hy⟩,_⟩ := (a.pair h.xi h.flip.xi).resolve_left h.not_easy
  have hh := hu.elim (Frame.sheltered hg hx) (Frame.sheltered hg hy)
  have hcard := Finset.card_sdiff_add_card_eq_card (show ({x,y}:Finset α) ⊆ g from
    Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
  rw [Finset.card_pair h.xne,a.row_size hg] at hcard
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (g \ {x,y}).card by omega)
  obtain ⟨hz,hz'⟩ := Finset.mem_sdiff.mp hz
  have hz₁ : z ≠ x := fun hn => hz' (by simp [hn])
  have hz₂ : z ≠ y := fun hn => hz' (by simp [hn])
  have heq : ({z,x,y} : Finset α) = g :=
    Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hz (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)))
      (by rw [a.row_size hg,Finset.card_eq_three.mpr ⟨z,x,y,hz₁,hz₂,h.xne,rfl⟩])
  exact ⟨z,h,hh hz,hz₁,hz₂,heq.symm ▸ hg⟩

namespace Sprig

variable (h : Sprig O E Q Z a e f x y z)
include h

lemma swap : Sprig O E Q Z a f e y x z :=
  ⟨h.flip,h.toe,h.toe_y,h.toe_x,by rw [Finset.pair_comm y x];exact h.bar⟩

lemma xe : x ∈ e := h.toFold.xe
lemma ey : y ∉ e := fun hy =>
  h.xne (Finset.mem_singleton.mp (h.front.one ▸ (show y ∈ e ∩ a.int from
    Finset.mem_inter.mpr ⟨hy,h.flip.xi⟩))).symm

lemma ez : z ∉ e := fun hz =>
  h.toe_x (Finset.mem_singleton.mp (h.front.one ▸ (show z ∈ e ∩ a.int from
    Finset.mem_inter.mpr ⟨hz,h.toe⟩)))

lemma outside : {z,x,y} ∉ del E a.int := fun hk =>
  Finset.disjoint_left.mp (mem_del.mp hk).2 (Finset.mem_insert_self ..) h.toe
lemma arm_out : e ∉ del E a.int := fun hk =>
  Finset.disjoint_left.mp (mem_del.mp hk).2 h.xe h.xi
lemma beam : ({z,x,y} : Finset α) ≠ e :=
  fun he => h.ez (he ▸ Finset.mem_insert_self ..)
lemma beam' : ({z,x,y} : Finset α) ≠ f :=
  fun he => h.swap.ez (he ▸ Finset.mem_insert_self ..)
lemma shelf : ({z,x,y}: Finset α) ⊆ a.int :=
  Finset.insert_subset h.toe (Finset.insert_subset h.xi (Finset.singleton_subset_iff.mpr h.flip.xi))
lemma small : del E a.int ⊆ brush E a e f x y z := Finset.subset_union_left
lemma crossbar : {z,x,y} ∈ brush E a e f x y z :=
  Finset.mem_union_right _ (Finset.mem_insert_self ..)
lemma arm₁ : e ∈ brush E a e f x y z := by simp [brush]
lemma arm₂ : f ∈ brush E a e f x y z := by simp [brush]
lemma sub : brush E a e f x y z ⊆ E :=
  Finset.union_subset (del_subset ..) (Finset.insert_subset (h.ha.sub h.bar)
    (Finset.insert_subset h.front.live (Finset.singleton_subset_iff.mpr h.flip.front.live)))
lemma diff : E \ brush E a e f x y z = a.rows.erase {z,x,y} := by
  have hx : E \ brush E a e f x y z = (E \ del E a.int) \ {{z,x,y},e,f} := by
    ext g
    simp only [brush,Finset.mem_sdiff,Finset.mem_union]
    tauto
  rw [hx,inc_del,h.account]
  ext g
  simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_erase]
  have he := (Finset.mem_sdiff.mp h.extrow).2
  have hf := (Finset.mem_sdiff.mp h.flip.extrow).2
  grind

lemma five : (E \ brush E a e f x y z).card = 5 := by
  rw [h.diff,Finset.card_erase_of_mem h.bar,a.six]
lemma proper : brush E a e f x y z ⊂ E :=
  Finset.ssubset_iff_of_subset h.sub |>.mpr (by
    obtain ⟨g,hg⟩ := Finset.card_pos.mp (show 0 < (E \ brush E a e f x y z).card by rw [h.five];decide)
    exact ⟨_,Finset.mem_sdiff.mp hg⟩)
lemma clean : Clean (brush E a e f x y z) := h.risk.piece.clean.mono h.sub

end Sprig

end Liu757


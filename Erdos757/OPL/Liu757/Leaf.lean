module

public import OPL.Liu757.Risk

@[expose] public section

/-!
# Keeping an old inner triple as the leaf of the replacement
In §5 we need no new names. An incompatible pair lies on an inner row;
keep that row and the two original arms. All labels, including the ordinary
label of the inner row, remain unchanged. The new family is an actual subset.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a b : Frame α} {u v i l : α}


set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

lemma Frame.sheltered (hn : g ∈ a.rows) (hx : x ∈ g) (hu : x ∈ a.uni) : g ⊆ a.int := by
  obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,hij⟩ := Finset.mem_image.mp hu
  have hj' : i ∈ Block.universal a.t := a.inj hij ▸ hj
  have ht : ∀ t, ∀ f ∈ Block.base t, ∀ i ∈ f,
      i ∈ Block.universal t → f ⊆ Block.interior := by decide +kernel
  exact Finset.image_subset_image (ht a.t _ hF i hi hj')

lemma Frame.tall (hg : g ∈ a.rows) (hn : ¬g ⊆ a.int) :
    ∃ x ∈ g, 3 ≤ deg a.rows x := by
  obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp hg
  have ht : ∀ t, ∀ f ∈ Block.base t,
      f ⊆ Block.interior ∨ ∃ i ∈ f, 3 ≤ deg (Block.base t) i := by decide +kernel
  obtain ⟨i,hi,hc⟩ := (ht _ _ hF).resolve_left (fun hs => hn (Finset.image_subset_image hs))
  let D := (Block.base a.t).filter (i ∈ ·)
  have hs : D.image (Finset.image a.g) ⊆ a.rows.filter (a.g i ∈ ·) := by
    intro f hf
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hk,hi⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hk,Finset.mem_image_of_mem _ hi⟩
  have hh := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ (Finset.image_injective a.inj)] at hh
  exact ⟨_,Finset.mem_image_of_mem a.g hi,hc.trans hh⟩

structure Leaf (O E : Family α) (a : Frame α) (e f : Finset α) (x y z : α) :
    Prop extends Crossing O E a e f x y where
  toe : z ∈ a.int
  toe_x : z ≠ x
  toe_y : z ≠ y
  bar : {z,x,y} ∈ a.rows

lemma Crossing.leaf (h : Crossing O E a e f x y) : ∃ z, Leaf O E a e f x y z := by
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

def brush (E : Family α) (a : Frame α) (e f : Finset α) (x y z : α) : Family α :=
  del E a.int ∪ {{z,x,y},e,f}

namespace Leaf

variable (h : Leaf O E a e f x y z)
include h

lemma swap : Leaf O E a f e y x z :=
  ⟨h.flip,h.toe,h.toe_y,h.toe_x,by rw [Finset.pair_comm y x];exact h.bar⟩

lemma xe : x ∈ e := h.toCrossing.xe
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

end Leaf

end Liu757

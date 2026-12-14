module

public import OPL.Liu757.Relay

@[expose] public section

/-!
# Tracing the new and old exterior rows
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


abbrev oldLabel (O K : Family α) := O ∩ K

namespace Relay
variable (h : Relay O E Q Z C x u v y z T e f g)
local notation "A₁" => anchor x u f
local notation "A₂" => anchor x v g
local notation "K₀" => carryOn E C f g
local notation "W₀" => carried E C x u v f g
local notation "J₀" => (oldLabel O K₀)
local notation "φ₀" => shiftArms x u v f g
include h

omit h in
lemma keep : K₀ ⊆ E \ C := Finset.sdiff_subset

omit h in
lemma retained : K₀ ⊆ W₀ := by
  intro e he
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)

lemma first : A₁ ∉ K₀ := fun he => h.new1.2 (keep he)
lemma second : A₂ ∉ K₀ := fun he => h.new2.2 (keep he)
lemma no1 : A₁ ∉ J₀ := fun he => h.first (Finset.mem_inter.mp he).2
lemma no2 : A₂ ∉ J₀ := fun he => h.second (Finset.mem_inter.mp he).2

lemma keep_e : e ∈ K₀ :=
  Finset.mem_sdiff.mpr ⟨h.atX.edge,by simp [h.ef,h.eg]⟩

lemma changed (ha : I ∈ E \ C) :
    (φ₀ I ∈ W₀) ∧ (∀ i ∈ I, i ∉ verts C → i ∈ φ₀ I) ∧
    (φ₀ I ∈ E \ C → φ₀ I = I) := by
  by_cases hf : I = f
  · subst I
    rw [shiftArms,ite_eq_left rfl]
    refine ⟨Finset.mem_insert_self ..,?_,fun hh => False.elim (h.new1.2 hh)⟩
    intro i hi hv
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun he => hv (he.symm ▸ h.uC),hi⟩)
  by_cases hg : I = g
  · subst I
    rw [shiftArms,ite_eq_right hf,ite_eq_left rfl]
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_,fun hh => False.elim (h.new2.2 hh)⟩
    intro i hi hv
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun he => hv (he.symm ▸ h.vC),hi⟩)
  rw [shiftArms,ite_eq_right hf,ite_eq_right hg]
  exact ⟨retained (Finset.mem_sdiff.mpr ⟨ha,by simp [hf,hg]⟩),fun _ hi _ => hi,fun _ => rfl⟩

lemma faithful (hi : I ∈ E \ C) (hj : W ∈ E \ C) (he : φ₀ I = φ₀ W) : I = W := by
  by_cases hh : φ₀ I ∈ E \ C
  · exact ((h.changed hi).2.2 hh).symm.trans (he.trans ((h.changed hj).2.2 (he ▸ hh)))
  have hv : φ₀ W ∉ E \ C := he ▸ hh
  have ht : ∀ a ∈ E \ C, φ₀ a ∉ E \ C → a = f ∨ a = g := by
    intro a ha hu
    by_contra! hn
    exact hu (by simp only [shiftArms,ite_eq_right hn.1,ite_eq_right hn.2];exact ha)
  rcases ht _ hi hh with hI|hI <;> rcases ht _ hj hv with hW|hW <;> subst I <;> subst W
  · rfl
  · simp [shiftArms,h.fg.symm,h.unique] at he
  · simp [shiftArms,h.fg.symm,h.unique.symm] at he
  rfl

lemma external (hi : i ∉ verts C) : deg E i ≤ deg W₀ i := by
  have hh : ∀ j ∈ E.filter (i ∈ ·), j ∈ E \ C := by
    intro j hj
    obtain ⟨hj,hk⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_sdiff.mpr ⟨hj,fun hv => hi (subset_verts hv hk)⟩
  refine Finset.card_le_card_of_injOn φ₀ ?_ ?_
  · intro j hj
    have ht := h.changed (hh j hj)
    exact Finset.mem_filter.mpr ⟨ht.1,ht.2.1 i (Finset.mem_filter.mp hj).2 hi⟩
  exact fun _ hj _ hk => h.faithful (hh _ hj) (hh _ hk)

lemma cold (hi : I ∈ del E (verts C)) : I ∈ K₀ := by
  obtain ⟨he,hn⟩ := mem_del.mp hi
  obtain ⟨i,hi⟩ := h.piece.clean _ he
  have hd := Finset.disjoint_left.mp hn
  have hno : I ∉ C := fun hh => hd hi (subset_verts hh hi)
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨he,hno⟩,?_⟩
  intro hh
  rcases Finset.mem_insert.mp hh with h1|h1
  · exact hd (h1.symm ▸ h.atU.tip) h.uC
  exact hd ((Finset.mem_singleton.mp h1).symm ▸ h.atV.tip) h.vC

lemma voyage : Voyage O E J₀ W₀ C ∅ ∅ φ₀ ∅ := by
  refine ⟨h.sharp,⟨del_subset ..,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · intro hs
    exact Finset.disjoint_left.mp (mem_del.mp (hs (Finset.mem_inter.mp h.ordX).1)).2 h.atX.tip h.xC
  · intro I hi
    exact ⟨fun hh => (Finset.mem_inter.mp hh).1,fun hh => Finset.mem_inter.mpr ⟨hh,h.cold hi⟩⟩
  · intro I hi _
    simp only [Finset.sdiff_empty]
    exact (h.changed hi).1
  · exact fun I hi _ => (h.changed hi).2.1
  · exact fun I hi _ hh => (h.changed hi).2.2 (keep (h.cold hh))
  · exact fun I hi _ W hw _ => h.faithful hi hw
  exact fun _ hi => (h.external hi).trans (Nat.le_add_right _ _)

end Relay
end Liu757

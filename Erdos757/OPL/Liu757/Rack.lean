module

public import OPL.Liu757.SixLists

@[expose] public section

/-!
# The six complete reads force an F with a high point
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


open Block

lemma map_deg {β : Type*} [DecidableEq β] {R₀ : Family β} {φ : β → α}
    (hi : Function.Injective φ) (hs : embeds R₀ φ E) (j : β) : deg R₀ j ≤ deg E (φ j) := by
  have hm : (fan R₀ j).image (Finset.image φ) ⊆ fan E (φ j) := by
    intro e he
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp he
    exact mem_fan.mpr ⟨hs (Finset.mem_image_of_mem _ (mem_fan.mp hA).1),
      Finset.mem_image_of_mem _ (mem_fan.mp hA).2⟩
  have hh := Finset.card_le_card hm
  rw [Finset.card_image_of_injective _ (Finset.image_injective hi),fan,fan,inc_singleton,
    inc_singleton] at hh
  exact hh

def Frame.extendHub (b : Frame α) (v : α) : Option (Fin 9) → α
  | none => v
  | some i => b.g i

namespace Wide
variable (h : Wide O E B F b v)
include h

lemma slot (i : Fin 9) : b.g i ≠ v := by
  intro hi
  have hh : i ∈ interior ∪ ends := (by decide : ∀ i, i ∈ interior ∪ ends) i
  rcases Finset.mem_union.mp hh with hh|hh
  · exact h.away (hi ▸ (Finset.mem_image_of_mem b.g hh : b.g i ∈ b.int))
  exact h.root (hi ▸ (Finset.mem_image_of_mem b.g hh : b.g i ∈ b.ext))

lemma hub_inj : Function.Injective (b.extendHub v) := by
  rintro (_|i) (_|j) h'
  · rfl
  · exact False.elim (h.slot j h'.symm)
  · exact False.elim (h.slot i h')
  · exact congrArg some (b.inj h')

lemma rack_sub (hw : ∀ A ∈ F.image b.read, A.card = 2) :
    embeds (rack (F.image b.read) b.t) (b.extendHub v) (E ∩ O) := by
  intro e he
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp he
  have hc : b.extendHub v ∘ some = b.g := rfl
  rcases Finset.mem_union.mp hA with hA|hA
  · obtain ⟨A,hh,rfl⟩ := Finset.mem_image.mp hA
    rw [Finset.image_image,hc]
    exact (Finset.inter_subset_inter h.sub.1 (Finset.Subset.refl O))
      (h.on (Finset.mem_image_of_mem _ hh))
  obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hA
  have hh := hw _ ha
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ha
  rw [Finset.image_insert,Finset.image_image,hc,b.read_eq]
  change insert v (f ∩ b.int) ∈ E ∩ O
  have hk : insert v (f ∩ b.int) = f := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset (h.hub hf) Finset.inter_subset_left)
    rw [Finset.card_insert_of_notMem (fun hv => h.away (Finset.mem_inter.mp hv).2),
      ←b.read_card,hh,h.edge hf]
  rw [hk]
  exact h.member hf

lemma high_f7 (hk : SplitArms (F.image b.read) b.t) :
    ∃ φ : Fin 7 → α, Function.Injective φ ∧ embeds f7 φ (E ∩ O) ∧ ∃ j, 4 ≤ deg E (φ j) := by
  obtain ⟨hw,g,hi,hs,j,hj⟩ := hk
  have hr := h.rack_sub hw
  refine ⟨b.extendHub v ∘ g,h.hub_inj.comp hi,?_,j,
    hj.trans ((map_deg h.hub_inj hr _).trans (deg_subset Finset.inter_subset_left _))⟩
  intro e he
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp he
  apply hr
  exact Finset.mem_image.mpr ⟨_,hs (Finset.mem_image_of_mem _ hA),Finset.image_image⟩

end Wide
end Liu757

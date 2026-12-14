module

public import OPL.Liu757.Reef

@[expose] public section

/-!
# Covering the core and six spokes by three points after the pair and triple
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

def sails (d : Dock α) (u x y v z : α) := insert ({x,y} : Finset α) (insert {u,v,z} d.sand)
def chalk (d : Dock α) (u x y v z : α) := d.O \ ({({x,y} : Finset α),{u,v,z}} : Family α)

namespace Bows
variable (h : d.Bows u x y v z)
include h

lemma rescue (ht : IsTransversal (d.sails u x y v z) T) : τ d.E ≤ T.card + 3 := by
  have ht' : IsTransversal d.sand T := fun _ hg =>
    ht _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hg))
  obtain ⟨b,hb0⟩ := ht _ (Finset.mem_insert_self ..)
  obtain ⟨a,ha0⟩ := ht _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  obtain ⟨hb',hb⟩ := Finset.mem_inter.mp hb0
  obtain ⟨ha',ha⟩ := Finset.mem_inter.mp ha0
  have hm : ∃ K : Finset (Fin 7), K.card = 3 ∧ IsTransversal f7 K ∧
      (u ∈ T ∨ x ∈ T ∨ 1 ∈ K) ∧
      (u ∈ T ∨ y ∈ T ∨ 2 ∈ K) ∧
      (v ∈ T ∨ x ∈ T ∨ 3 ∈ K) ∧
      (v ∈ T ∨ y ∈ T ∨ 4 ∈ K) ∧
      (z ∈ T ∨ x ∈ T ∨ 5 ∈ K) ∧
      (z ∈ T ∨ y ∈ T ∨ 6 ∈ K) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb' ha'
    rcases hb' with rfl|rfl <;> rcases ha' with rfl|rfl|rfl
    · exact ⟨{1,4,6},by decide,by unfold IsTransversal f7;decide +kernel,
        .inl ha,.inl ha,.inr (.inl hb),.inr (.inr (by decide)),.inr (.inl hb),.inr (.inr (by decide))⟩
    · exact ⟨{2,3,6},by decide,by unfold IsTransversal f7;decide +kernel,
        .inr (.inl hb),.inr (.inr (by decide)),.inl ha,.inl ha,.inr (.inl hb),.inr (.inr (by decide))⟩
    · exact ⟨{2,4,5},by decide,by unfold IsTransversal f7;decide +kernel,
        .inr (.inl hb),.inr (.inr (by decide)),.inr (.inl hb),.inr (.inr (by decide)),.inl ha,.inl ha⟩
    · exact ⟨{2,3,5},by decide,by unfold IsTransversal f7;decide +kernel,
        .inl ha,.inl ha,.inr (.inr (by decide)),.inr (.inl hb),.inr (.inr (by decide)),.inr (.inl hb)⟩
    · exact ⟨{1,4,5},by decide,by unfold IsTransversal f7;decide +kernel,
        .inr (.inr (by decide)),.inr (.inl hb),.inl ha,.inl ha,.inr (.inr (by decide)),.inr (.inl hb)⟩
    · exact ⟨{1,3,6},by decide,by unfold IsTransversal f7;decide +kernel,
        .inr (.inr (by decide)),.inr (.inl hb),.inr (.inr (by decide)),.inr (.inl hb),.inl ha,.inl ha⟩
  obtain ⟨K,hk,hf,h1,h2,h3,h4,h5,h6⟩ := hm
  have hit (i : Fin 7) (a b : α) (hh : a ∈ T ∨ b ∈ T ∨ i ∈ K) :
      (({d.ρ i,a,b} : Finset α) ∩ (T ∪ K.image d.ρ)).Nonempty := by
    rcases hh with hv|hi|hj
    · exact ⟨a,Finset.mem_inter.mpr ⟨by simp,Finset.mem_union_left _ hv⟩⟩
    · exact ⟨b,Finset.mem_inter.mpr ⟨by simp,Finset.mem_union_left _ hi⟩⟩
    exact ⟨_,Finset.mem_inter.mpr ⟨Finset.mem_insert_self ..,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)⟩⟩
  have hh : IsTransversal d.E (T ∪ K.image d.ρ) := by
    intro e he
    by_cases hm : e ∈ d.core
    · exact ((print_hit d.ρ hf) _ hm).mono (Finset.inter_subset_inter (Finset.Subset.refl _)
        Finset.subset_union_right)
    have hl : e ∈ d.land := Finset.mem_sdiff.mpr ⟨he,hm⟩
    rw [d.wire_divide,h.wires] at hl
    rcases Finset.mem_union.mp hl with hl|hl
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
      fin_cases i
      · exact ((show (0:Fin 7) ∉ six by decide) hi).elim
      · exact hit _ _ _ h1
      · exact hit _ _ _ h2
      · exact hit _ _ _ h3
      · exact hit _ _ _ h4
      · exact hit _ _ _ h5
      · exact hit _ _ _ h6
    exact (ht' _ hl).mono (Finset.inter_subset_inter (Finset.Subset.refl _) Finset.subset_union_left)
  have hb := (tau_le hh).trans (Finset.card_union_le _ _)
  rwa [Finset.card_image_of_injective _ d.inj,hk] at hb

lemma admiss : Admiss (d.chalk u x y v z) (d.sails u x y v z) := by
  constructor
  · intro e he
    simp only [sails,Finset.mem_insert] at he
    rcases he with rfl|rfl|he
    · exact Finset.insert_nonempty ..
    · exact Finset.insert_nonempty ..
    exact d.sea.clean _ he
  · intro e he
    simp only [sails,Finset.mem_insert] at he
    rcases he with rfl|rfl|he
    · exact h.sizes.1.le.trans (by decide)
    · exact h.sizes.2.1.le
    exact d.sea.size _ he
  apply d.sea.ordinary.mono
  intro e he
  simp only [sails,chalk,Finset.mem_inter,Finset.mem_insert,Finset.mem_sdiff,Finset.mem_singleton] at he ⊢
  tauto

end Bows
end Dock
end Liu757

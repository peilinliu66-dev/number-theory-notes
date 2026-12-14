module

public import OPL.Liu757.SeparateTips

@[expose] public section

/-!
# An extra marked triple on the three contacts
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

lemma core_needs (d : Dock α) : 3 ≤ τ d.core := by
  obtain ⟨T,ht⟩ := (d.src.piece.clean.mono d.inside).opt
  obtain ⟨S,hS,hs⟩ := name_pre (ht.sub.trans d.names.subset)
  have hh : ∀ U ∈ (Finset.univ : Finset (Fin 7)).powerset, IsTransversal f7 U → 3 ≤ U.card := by
    unfold IsTransversal f7;decide +kernel
  rw [← ht.2,hs,Finset.card_image_of_injective _ d.inj]
  exact hh S (Finset.mem_powerset.mpr hS) (hit_print d.inj (hs ▸ ht.1))

lemma indispensable (d : Dock α) (he : e ∈ d.wires) : τ d.sand + 4 ≤ τ d.E := by
  have ha := (mem_inc.mp he).1
  have hb := (Finset.mem_sdiff.mp ha).1
  have hc := d.src.piece.crit _ hb
  have hs : d.core ∪ d.sand ⊆ d.E.erase e := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg|hg
    · exact Finset.mem_erase.mpr ⟨fun hh => (Finset.mem_sdiff.mp ha).2 (hh ▸ hg),d.inside hg⟩
    exact Finset.mem_erase.mpr ⟨fun hh => (mem_inc.mp he).2 (mem_del.mp (show e ∈ d.sand from hh ▸ hg)).2,
      (mem_del.mp hg).1⟩
  have ht := (d.src.piece.clean.mono (Finset.erase_subset _ _)).tau_mono hs
  rw [tau_add (d.src.piece.clean.mono d.inside) d.sea.clean
    (d.sea_far (Finset.Subset.refl _)).symm] at ht
  have := d.core_needs;unfold sand;omega

abbrev line (d : Dock α) (x y z : α) := insert ({x,y,z} : Finset α) d.sand
abbrev hue (d : Dock α) (x y z : α) := d.O.erase {x,y,z}

namespace Trio
variable (h : Trio d x y z)
include h

set_option maxRecDepth 10000
lemma rescue (ht : IsTransversal (d.line x y z) T) : τ d.E ≤ T.card + 3 := by
  have ht' : IsTransversal d.sand T := fun _ hg => ht _ (Finset.mem_insert_of_mem hg)
  obtain ⟨i,hi⟩ := ht _ (Finset.mem_insert_self ..)
  obtain ⟨hi,hs⟩ := Finset.mem_inter.mp hi
  have hm : ∃ U : Finset (Fin 7), U.card = 3 ∧ IsTransversal f7 U ∧
      (x ∈ T ∨ 1 ∈ U ∨ 4 ∈ U) ∧ (y ∈ T ∨ 2 ∈ U ∨ 5 ∈ U) ∧ (z ∈ T ∨ 3 ∈ U ∨ 6 ∈ U) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact ⟨{2,3,5},by decide,by unfold IsTransversal f7;decide +kernel,.inl hs,.inr (by decide),.inr (by decide)⟩
    · exact ⟨{1,3,6},by decide,by unfold IsTransversal f7;decide +kernel,.inr (by decide),.inl hs,.inr (by decide)⟩
    exact ⟨{1,4,5},by decide,by unfold IsTransversal f7;decide +kernel,.inr (by decide),.inr (by decide),.inl hs⟩
  obtain ⟨U,hu,hk,hx,hy,hz⟩ := hm
  have hit (i j : Fin 7) (v : α) (hh : v ∈ T ∨ i ∈ U ∨ j ∈ U) :
      (d.gang i j v ∩ (T ∪ U.image d.ρ)).Nonempty := by
    rcases hh with hv|hi|hj
    · exact ⟨v,Finset.mem_inter.mpr ⟨by simp [gang],Finset.mem_union_left _ hv⟩⟩
    · exact ⟨_,Finset.mem_inter.mpr ⟨Finset.mem_insert_self ..,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)⟩⟩
    exact ⟨d.ρ j,Finset.mem_inter.mpr ⟨by simp [gang], Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)⟩⟩
  have hh : IsTransversal d.E (T ∪ U.image d.ρ) := by
    intro e he
    by_cases hm : e ∈ d.core
    · exact ((print_hit d.ρ hk) _ hm).mono (Finset.inter_subset_inter (Finset.Subset.refl _)
        Finset.subset_union_right)
    have hl : e ∈ d.land := Finset.mem_sdiff.mpr ⟨he,hm⟩
    rw [d.wire_divide,h.wires_eq] at hl
    rcases Finset.mem_union.mp hl with hl|hl
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with rfl|rfl|rfl
      · exact hit _ _ _ hx
      · exact hit _ _ _ hy
      exact hit _ _ _ hz
    exact (ht' _ hl).mono (Finset.inter_subset_inter (Finset.Subset.refl _) Finset.subset_union_left)
  have hb := (tau_le hh).trans (Finset.card_union_le _ _)
  rwa [Finset.card_image_of_injective _ d.inj,hu] at hb

lemma fresh : ({x,y,z} : Finset α) ∉ d.sand := by
  intro he
  obtain ⟨T,ht⟩ := d.sea.clean.opt
  have hm := h.rescue (T:=T) (by rw [line,Finset.insert_eq_of_mem he];exact ht.1)
  have hn := d.indispensable (d.stud h.one)
  rw [ht.2] at hm;unfold sand at hn;omega

end Trio
end Dock
end Liu757

module

public import OPL.Liu757.Foredeck

@[expose] public section

/-!
# A cover meeting the removed terminals saves an extra unit
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace Fleet
variable (p : Fleet α)
open Dock
attribute [local irreducible] f7

lemma unroll : p.mid = p.block ∪ p.d.sand := by rw [mid,block,cargo,Finset.insert_union]

lemma deposit : p.d.kit ⊆ p.cargo ∪ {p.heel,p.toe} := by
  intro e he
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp he
  rw [p.d.wire_divide,p.legs.wires] at hg
  rcases Finset.mem_union.mp hg with ha|ha
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    rw [(p.legs.put hi).map]
    simp only [cargo,jaws,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    fin_cases i
    · exact ((show (0 : Fin 7) ∉ six by decide) hi).elim
    · exact .inl (.inl (.inl rfl))
    · exact .inl (.inl (.inr (.inr (.inl rfl))))
    · exact .inl (.inl (.inr (.inr (.inr rfl))))
    · exact .inl (.inl (.inr (.inl rfl)))
    · exact .inr (.inl rfl)
    exact .inr (.inr rfl)
  rw [p.d.sand_eq ha]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)

lemma embark : p.jaws ⊆ p.d.kit := by
  intro e he
  have go {U : Finset α} {j : Fin 7} (hh : p.d.Leg j U) :
      insert (p.d.ρ (Masts.hinge j)) U ∈ p.d.kit :=
    Finset.mem_image.mpr ⟨_,hh.arm.edge,hh.map⟩
  simp only [jaws,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl
  · exact go p.legs.a0
  · exact go p.legs.a1
  · exact go p.legs.a3
  exact go p.legs.a4

lemma force : p.cargo ⊆ p.d.kit :=
  Finset.union_subset p.embark (fun _ he => Finset.mem_image.mpr ⟨_,p.d.sand_in he,p.d.sand_eq he⟩)

lemma saved : τ p.d.E ≤ τ p.d.deck + 1 :=
  p.d.ticket (fun _ he => Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
    (p.smooth.transit.big' he))) Finset.subset_union_left (fun g hg =>
      ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem p.d.close hg),Finset.Subset.refl _⟩)

lemma freight (ht : IsTransversal p.mid T) (hm : ¬ Disjoint p.heel (T ∪ U))
    (hn : ¬ Disjoint p.toe (T ∪ U)) (hf : ¬ Disjoint p.d.foot (T ∪ U)) :
    τ p.d.E ≤ T.card + U.card + 1 := by
  have hh : IsTransversal p.d.deck (T ∪ U) := by
    intro e he
    have ext' (he' : e ∈ p.mid) := (ht _ he').mono (Finset.inter_subset_inter
      (Finset.Subset.refl _) (Finset.subset_union_left (s₁:=T) (s₂:=U)))
    have aux (hs : ¬ Disjoint e (T ∪ U)) : (e ∩ (T ∪ U)).Nonempty := by
      obtain ⟨i,hi,hv⟩ := Finset.not_disjoint_iff.mp hs
      exact ⟨_,Finset.mem_inter.mpr ⟨hi,hv⟩⟩
    rcases Finset.mem_union.mp he with he|he
    · rcases Finset.mem_insert.mp he with rfl|he
      · exact ext' (Finset.mem_insert_self ..)
      rw [Finset.mem_singleton.mp he];exact (show (p.d.foot ∩ (T ∪ U)).Nonempty by
        obtain ⟨i,hi,hv⟩ := Finset.not_disjoint_iff.mp hf; exact ⟨_,Finset.mem_inter.mpr ⟨hi,hv⟩⟩)
    rcases Finset.mem_union.mp (p.deposit he) with h0|h0
    · exact ext' (Finset.mem_insert_of_mem h0)
    rcases Finset.mem_insert.mp h0 with rfl|h0
    · exact aux hm
    apply aux; rwa [Finset.mem_singleton.mp h0]
  exact p.saved.trans (Nat.add_le_add_right ((tau_le hh).trans (Finset.card_union_le ..)) _)

lemma raise (ht : IsTransversal p.mid T) : τ p.d.E ≤ T.card + 3 := by
  have hh := p.freight (U:={p.d.ρ 5,p.d.ρ 6}) ht
    (Finset.not_disjoint_iff.mpr ⟨_,Finset.mem_insert_self ..,by simp⟩)
    (Finset.not_disjoint_iff.mpr ⟨_,Finset.mem_insert_self ..,by simp⟩)
    (Finset.not_disjoint_iff.mpr ⟨p.d.ρ 5,by simp [foot],by simp⟩)
  rw [Finset.card_pair (p.d.nodup (by decide))] at hh
  omega

lemma bonus (ht : IsTransversal p.mid T) (hx : x ∈ T) (hi : x ∈ p.tips) :
    τ p.d.E ≤ T.card + 2 := by
  rcases Finset.mem_union.mp hi with hi|hi
  · have hh := p.freight (U:={p.d.ρ 6}) ht
      (Finset.not_disjoint_iff.mpr ⟨_,Finset.mem_insert_of_mem hi,Finset.mem_union_left _ hx⟩)
      (Finset.not_disjoint_iff.mpr ⟨_,Finset.mem_insert_self ..,by simp⟩)
      (Finset.not_disjoint_iff.mpr ⟨p.d.ρ 6,by simp [foot],by simp⟩)
    rwa [Finset.card_singleton] at hh
  have hh := p.freight (U:={p.d.ρ 5}) ht
    (Finset.not_disjoint_iff.mpr ⟨_,Finset.mem_insert_self ..,by simp⟩)
    (Finset.not_disjoint_iff.mpr ⟨_,Finset.mem_insert_of_mem hi,Finset.mem_union_left _ hx⟩)
    (Finset.not_disjoint_iff.mpr ⟨p.d.ρ 5,by simp [foot],by simp⟩)
  rwa [Finset.card_singleton] at hh

end Fleet
end Liu757

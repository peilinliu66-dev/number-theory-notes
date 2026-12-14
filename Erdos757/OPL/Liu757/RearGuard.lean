module

public import OPL.Liu757.HarbourSum

@[expose] public section

/-!
# The two comparisons H₄,H₅, including the actual opposite terminal incidences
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


variable {n : Fin 7}

def back (n : Fin 7) := if n = 5 then p.toe else p.heel
def stern (n : Fin 7) := if n = 5 then p.Z else p.W

lemma rearOff (n : Fin 7) : p.stern n ⊆ p.tips := by
  unfold stern;split
  · exact Finset.subset_union_right
  exact Finset.subset_union_left

lemma rearMeet (hi : i ∉ verts p.d.core) (n : Fin 7) : i ∈ p.back n ↔ i ∈ p.stern n := by
  have h5 : i ≠ p.d.ρ 5 := fun h => hi (h.symm ▸ p.d.loc _)
  have h6 : i ≠ p.d.ρ 6 := fun h => hi (h.symm ▸ p.d.loc _)
  unfold back stern
  split <;> simp [toe,heel,h5,h6]

lemma rear2 (n : Fin 7) : (p.stern n).card = 2 := by
  unfold stern;split
  · exact p.ring.t5
  exact p.ring.t2

lemma rampLand (hg : g ∈ p.ramp n \ p.d.core) : g ∈ p.d.land :=
  Finset.mem_sdiff.mpr ⟨(mem_del.mp (Finset.mem_sdiff.mp hg).1).1,(Finset.mem_sdiff.mp hg).2⟩

lemma located (hn : n = 5 ∨ n = 6) (hg : g ∈ p.ramp n \ p.d.core) (hb : g ≠ p.back n) :
    p.d.close g ∈ p.cargo := by
  have hland := p.rampLand hg
  have hno := (mem_del.mp (Finset.mem_sdiff.mp hg).1).2
  rcases Finset.mem_union.mp (p.deposit (Finset.mem_image_of_mem p.d.close hland)) with hh|hh
  · exact hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  exfalso
  have ht : g = p.heel ∨ g = p.toe :=
    hh.imp (fun h => p.smooth.inj hland p.legs.a2.arm.edge (h.trans p.legs.a2.map.symm))
      (fun h => p.smooth.inj hland p.legs.a5.arm.edge (h.trans p.legs.a5.map.symm))
  have hue := Finset.disjoint_singleton_right.mp hno
  rcases hn with rfl|rfl
  · have h := ht.resolve_right (fun h => hb (by simpa [back] using h))
    exact hue (h.symm ▸ p.legs.a2.arm.tip)
  have h := ht.resolve_left (fun h => hb (by simpa [back] using h))
  exact hue (h.symm ▸ p.legs.a5.arm.tip)

lemma nearby (hn : n = 5 ∨ n = 6) (hi : i ∉ verts p.d.core) :
    deg (p.ramp n) i ≤ deg p.mid i + deg {p.stern n} i := by
  have hh : deg ((p.ramp n).erase (p.back n)) i ≤ deg p.mid i := by
    have hl {f} (hf : f ∈ ((p.ramp n).erase (p.back n)).filter (i ∈ ·)) :
        f ∈ p.ramp n \ p.d.core :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp hf).1,
        fun h => hi (subset_verts h (Finset.mem_filter.mp hf).2)⟩
    exact Finset.card_le_card_of_injOn p.d.close
      (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
        (p.located hn (hl hf) (Finset.mem_erase.mp (Finset.mem_filter.mp hf).1).1),
        p.d.into (Finset.mem_filter.mp hf).2 (fun h => hi (h.symm ▸ p.d.loc 4))⟩)
      (fun _ hf _ hg => p.smooth.inj (p.rampLand (hl hf)) (p.rampLand (hl hg)))
  have hs : p.ramp n ⊆ (p.ramp n).erase (p.back n) ∪ {p.back n} := by
    intro g hg; simp [hg]
  have := deg_subset hs i
  have hz := deg_add_inter ((p.ramp n).erase (p.back n)) {p.back n} i
  simp only [deg_single,p.rearMeet hi] at hz
  rw [deg_single]
  omega

lemma populous (hi : i ∈ p.U ∪ p.V) : 3 ≤ deg p.mid i := by
  have hc : i ∈ p.contacts := Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  have hg : i ∉ verts p.d.core := Finset.disjoint_left.mp p.dry' hc
  have hh := (p.outside (Finset.mem_union_right _ hc)).2
  rw [←p.d.dry hg] at hh
  have hp := hh.trans (p.smooth.preserve (fun h => hg (h.symm ▸ p.d.loc 4)))
  have ha : i ∉ p.heel := (Finset.mem_insert.not.mpr (not_or.mpr
    ⟨fun h => hg (h.symm ▸ p.d.loc 5),fun hw => Finset.disjoint_left.mp p.separated (Finset.mem_union_left _ hw) hc⟩))
  have hb : i ∉ p.toe := (Finset.mem_insert.not.mpr (not_or.mpr
    ⟨fun h => hg (h.symm ▸ p.d.loc 6),fun hw => Finset.disjoint_left.mp p.separated (Finset.mem_union_right _ hw) hc⟩))
  refine hp.trans (Finset.card_le_card ?_)
  intro q hq
  obtain ⟨hm,hq⟩ := Finset.mem_filter.mp hq
  refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ((Finset.mem_union.mp (p.deposit hm)).resolve_right ?_),hq⟩
  simp only [Finset.mem_insert,Finset.mem_singleton]
  exact not_or.mpr ⟨fun h => ha (h ▸ hq),fun h => hb (h ▸ hq)⟩

end Fleet
end Liu757


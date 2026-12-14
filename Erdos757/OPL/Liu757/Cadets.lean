module

public import OPL.Liu757.Mooring

@[expose] public section

/-!
# The three flaps, and all unmodified exterior rows, lift literally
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

def ramp (n : Fin 7) := del p.d.E {p.d.ρ n}

lemma rampSand (n : Fin 7) : p.d.sand ⊆ p.ramp n := by
  intro f hf
  obtain ⟨hf,hg⟩ := mem_del.mp hf
  exact mem_del.mpr ⟨hf,hg.mono_right (Finset.singleton_subset_iff.mpr (p.d.loc _))⟩

lemma rampDel (n : Fin 7) : del (p.ramp n) (verts p.d.core) = p.d.sand := by
  ext f
  exact ⟨fun h => mem_del.mpr ⟨(mem_del.mp (mem_del.mp h).1).1,(mem_del.mp h).2⟩,
    fun h => mem_del.mpr ⟨p.rampSand n h,(mem_del.mp h).2⟩⟩

lemma rampLeg {k : Fin 7} {I : Finset α} (h : p.d.Leg k I) (hne : n ≠ k) :
    insert (p.d.ρ k) I ∈ p.ramp n ∩ p.d.O := by
  obtain ⟨he,ho⟩ := Finset.mem_inter.mp (h.incident p.hw)
  exact Finset.mem_inter.mpr ⟨mem_del.mpr ⟨he,Finset.disjoint_singleton_right.mpr
    fun hi => (Finset.mem_insert.mp hi).elim (p.d.nodup hne) (h.avoids _)⟩,ho⟩

lemma swapRight (hn : n = 5 ∨ n = 6) :
    p.right.image (Equiv.swap p.d.point p.d.t) ∈ p.ramp n ∩ p.d.O := by
  rw [←show p.d.close (insert p.d.t p.V) = p.right from p.legs.a1.map,
    p.smooth.inverse p.legs.a1.arm.edge (Finset.mem_insert_self ..)]
  apply p.rampLeg p.legs.a1
  rcases hn with rfl|rfl <;> decide

lemma ordinaryReturn (hn : n = 5 ∨ n = 6)
    (hQ : ∀ f ∈ p.d.sand, f ∈ Q ↔ f ∈ p.d.O)
    (hg : g ∈ p.cargo) (hg' : g ∈ Q) :
    g ∈ p.ramp n ∩ p.d.O ∨
      (p.d.point ∈ g ∧ g.image (Equiv.swap p.d.point p.d.t) ∈ p.ramp n ∩ p.d.O) := by
  rcases Finset.mem_union.mp hg with hg|hg
  · simp only [jaws,Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl|rfl|rfl|rfl
    · left;apply p.rampLeg p.legs.a0;rcases hn with rfl|rfl <;> decide
    · exact .inr ⟨Finset.mem_insert_self ..,p.swapRight hn⟩
    · left;apply p.rampLeg p.legs.a3;rcases hn with rfl|rfl <;> decide
    left;apply p.rampLeg p.legs.a4;rcases hn with rfl|rfl <;> decide
  exact .inl (Finset.mem_inter.mpr ⟨p.rampSand n hg,(hQ _ hg).mp hg'⟩)

lemma room (hi : i ∈ verts p.cargo) (hc : i ∈ verts p.d.core) : i ∈ p.d.top := by
  obtain ⟨e,he,hix⟩ := mem_verts.mp hi
  rcases Finset.mem_union.mp he with he|he
  · exact (Finset.mem_union.mp (p.fore (Finset.mem_insert_of_mem he) hix)).resolve_right
      (fun hh => Finset.disjoint_left.mp p.dry' hh hc)
  exact (Finset.disjoint_left.mp (mem_del.mp he).2 hix hc).elim

lemma clearance (hc : i ∈ verts p.d.core) (hi : i ≠ p.d.point) : deg p.cargo i ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro f hf0 g hg0
  obtain ⟨hf,hfi⟩ := Finset.mem_filter.mp hf0
  obtain ⟨hg,hgi⟩ := Finset.mem_filter.mp hg0
  have ge : p.Gate p.cargo := p.gate_mono (p.normal (p.d.sea_far (Finset.Subset.refl _)))
    (Finset.union_subset_union (Finset.subset_insert ..) (Finset.Subset.refl _))
  have hf' : f ≠ p.d.top := fun h => p.topfree (h ▸ hf)
  have hg' : g ≠ p.d.top := fun h => p.topfree (h ▸ hg)
  have hm := p.room (subset_verts hf hfi) hc
  simp only [top,Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · contradiction
  · exact (((p.lateral ge hf).1 hfi).resolve_left hf').trans
      (((p.lateral ge hg).1 hgi).resolve_left hg').symm
  exact (((p.lateral ge hf).2 hfi).resolve_left hf').trans
      (((p.lateral ge hg).2 hgi).resolve_left hg').symm

end Fleet
end Liu757


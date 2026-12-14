module

public import OPL.Liu757.Rigging

@[expose] public section

/-!
# Two copies: the other centre, private row and isolated terminal
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Quay
variable (d : Quay α)

variable [Infinite α] {h i j : Fin 7}
attribute [local irreducible] f7

structure CrossMast (s : α) (U : Finset α) : Prop where
  only : d.cargo = {U}
  lights : d.lights = insert s U
  spare : s ∉ U
  lone : s ∉ verts d.dock.board
  height : ∀ x ∈ d.lights, 3 ≤ deg d.E x

omit [Infinite α] in
lemma otherDeck : del d.core d.Z = {d.bar} := by
  rw [d.norm]
  ext e
  rw [mem_del]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  have h1 := d.oneYes
  have h2 := d.twoYes
  have h3 := d.threeYes
  constructor
  · rintro ⟨rfl|rfl|rfl|rfl|h,hv⟩
    · exact (Finset.disjoint_left.mp hv (show d.ρ 1 ∈ d.sOne by simp [sOne]) h1).elim
    · exact (Finset.disjoint_left.mp hv (show d.ρ 3 ∈ d.sTwo by simp [sTwo]) h2).elim
    · exact (Finset.disjoint_left.mp hv (show d.ρ 5 ∈ d.sThree by simp [sThree]) h3).elim
    · exact (Finset.disjoint_left.mp hv h1 h1).elim
    exact h
  rintro rfl
  exact ⟨by tauto,by simp [bar,d.mark,d.name]⟩

lemma otherLights : verts d.core \ d.Z = insert (d.ρ 0) d.bar := by
  ext x
  constructor
  · rintro hx
    obtain ⟨ha,hz⟩ := Finset.mem_sdiff.mp hx
    by_cases hh : x = d.ρ 0
    · exact Finset.mem_insert.mpr (.inl hh)
    exact Finset.mem_insert_of_mem (d.redNames ha hh hz)
  intro hx
  simp only [bar, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl <;>
    exact Finset.mem_sdiff.mpr ⟨d.actor _,by simp [d.mark,d.name]⟩

lemma figureCase (hf : Figure d.O d.E d.B) : ∃ s U, d.CrossMast s U := by
  obtain ⟨φ,hi,ha,hz⟩ := (d.ctx.swap hf).renumber
  let a : Quay α := ⟨d.O,d.E,d.Q,d.Z,d.core,φ,hi,by rw [←ha]; exact d.ctx.swap hf,hz⟩
  have hb : d.B = a.core := ha
  have hl : d.lights = insert (a.ρ 0) a.bar := by
    rw [lights,hb];exact a.otherLights
  refine ⟨a.ρ 0,a.bar,by rw [cargo,hb];exact a.otherDeck,hl,by simp [bar,a.name],?_,?_⟩
  · intro h
    obtain ⟨e,he,hh⟩ := mem_verts.mp h
    have hm := Finset.mem_inter.mp he
    have hg := mem_del.mp hm.1
    have hn : e ∉ a.core := by
      intro he'
      have hc : e ∈ del a.core a.Z :=
        mem_del.mpr ⟨he',hg.2.mono_right (subset_verts d.ctx.onLeft)⟩
      rw [a.otherDeck,Finset.mem_singleton] at hc
      rw [hc] at hh
      simp [bar,a.name] at hh
    exact a.dock.no_hub (Finset.mem_sdiff.mpr ⟨hg.1,hn⟩) hh
  intro x hx
  have hu := (Finset.mem_sdiff.mp hx).1
  rw [hb] at hu
  have ht : x ∈ verts a.dock.core := hu
  rw [a.dock.names] at ht
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  exact (a.full i).ge

namespace CrossMast
variable {d : Quay α} {s : α} (mast : d.CrossMast s U)
include mast

lemma triple : U ∈ d.cargo := by simp [mast.only]
lemma inside : U ∈ d.B := (mem_del.mp mast.triple).1
lemma tall (hv : x ∈ U) : 3 ≤ deg d.E x :=
  mast.height _ (by rw [mast.lights];exact Finset.mem_insert_of_mem hv)
lemma through (h : d.dock.Leg i V) (hv : d.ρ i ∈ d.Z) : s ∈ V := by
  by_contra hn
  have hu : V ⊆ U := by
    intro y hy
    have hm := d.lightLeg h hv hy
    rw [mast.lights] at hm
    exact (Finset.mem_insert.mp hm).resolve_left (fun he => hn (he ▸ hy))
  have hm := d.ctx.lin.linear _ (d.oldIn h hv) _ (d.ctx.enclosed mast.inside)
    (fun hh => Finset.disjoint_left.mp (mem_del.mp mast.triple).2 (hh ▸ h.arm.tip) hv)
  have := (Finset.card_le_card (Finset.subset_inter (Finset.subset_insert _ V) hu)).trans hm
  rw [h.two] at this;omega
end CrossMast

end Quay
end Liu757

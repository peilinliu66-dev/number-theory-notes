module

public import OPL.Liu757.Fleet

@[expose] public section

/-!
# A four-arm comparison on the actual erased board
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

abbrev left := insert p.d.point p.U
abbrev right := insert p.d.point p.V
abbrev port := insert (p.d.ρ 2) p.T
abbrev star := insert (p.d.ρ 3) p.I
abbrev heel := insert (p.d.ρ 5) p.W
abbrev toe := insert (p.d.ρ 6) p.Z
def jaws : Family α := {p.left,p.right,p.port,p.star}
def block := insert p.d.top p.jaws
def cargo := p.jaws ∪ p.d.sand
def mid := insert p.d.top p.cargo
def tips := p.W ∪ p.Z
def contacts := p.U ∪ p.V ∪ p.T ∪ p.I

lemma top3 : p.tips.card = 4 := by
  rw [tips,Finset.card_union_of_disjoint p.free,p.ring.t2,p.ring.t5]

lemma separated : Disjoint p.tips p.contacts :=
  Finset.disjoint_union_left.mpr ⟨p.pick.free2,p.pick.free5⟩
lemma dry : Disjoint p.tips (verts p.d.core) :=
  Finset.disjoint_union_left.mpr ⟨p.legs.a2.off,p.legs.a5.off⟩
lemma dry' : Disjoint p.contacts (verts p.d.core) :=
  Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨p.legs.a0.off,p.legs.a1.off⟩,p.legs.a3.off⟩,p.legs.a4.off⟩

lemma arms : p.d.Arms p.left (insert p.d.t p.V) :=
  ⟨p.legs.a0.arm,p.legs.a1.arm,p.legs.a0.dif p.legs.a1 (by decide)⟩
lemma apart : Disjoint p.left (insert p.d.t p.V) := by
  rw [left,Finset.disjoint_insert_left,Finset.disjoint_insert_right]
  exact ⟨fun hi => (Finset.mem_insert.mp hi).elim p.d.diff (p.legs.a1.avoids _),
    p.legs.a0.avoids _,p.ring.d0⟩
lemma smooth : Smooth p.d := p.arms.smooth p.hw p.apart
lemma lin : IsL3 p.d.seam := linear_merge p.hw p.arms p.apart p.legs.a3.bare p.legs.a4.bare

lemma green : p.block ⊆ p.d.seam := by
  intro e he
  simp only [block,jaws,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · exact p.d.top_here _
  · exact p.legs.a0.active p.hw
  · exact p.legs.a1.active p.hw
  · exact p.legs.a3.active p.hw
  exact p.legs.a4.active p.hw

lemma lamp {j : Fin 7} (hj : j ≠ 0) (hg : p.d.Leg j U) (hi : i ∈ U) :
    i ∈ verts p.d.E ∧ 3 ≤ deg p.d.E i := by
  have he := (Finset.mem_sdiff.mp hg.arm.edge).1
  have hc := p.hw.calm (p.d.low hj)
  exact ⟨subset_verts he (Finset.mem_insert_of_mem hi),hc.away
    (mem_fan.mpr ⟨he,hg.arm.tip⟩) (Finset.mem_insert_of_mem hi)
    (fun heq => hg.avoids _ (heq ▸ hi))⟩

lemma outside (hi : i ∈ p.tips ∪ p.contacts) : i ∈ verts p.d.E ∧ 3 ≤ deg p.d.E i := by
  simp only [tips,contacts,Finset.mem_union] at hi
  rcases hi with (h|h)|((h|h)|h)|h
  · exact p.lamp (by decide) p.legs.a2 h
  · exact p.lamp (by decide) p.legs.a5 h
  · exact p.lamp (by decide) p.legs.a0 h
  · exact p.lamp (by decide) p.legs.a1 h
  · exact p.lamp (by decide) p.legs.a3 h
  exact p.lamp (by decide) p.legs.a4 h

lemma fore (he : e ∈ p.block) (hi : i ∈ e) : i ∈ p.d.top ∪ p.contacts := by
  simp only [block,jaws,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · exact Finset.mem_union_left _ hi
  all_goals
    simp only [left,right,port,star,point,top,contacts,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_union] at hi ⊢
    tauto

lemma fore_disjoint (he : e ∈ p.block) : Disjoint p.tips e := by
  have ht : p.d.top ⊆ verts p.d.core := (subset_verts (show p.d.top ∈ p.d.fixed from
    Finset.mem_insert_self ..)).trans p.d.internal
  exact (Finset.disjoint_union_right.mpr ⟨p.dry.mono_right ht,p.separated⟩).mono_right
    (fun _ hi => p.fore he hi)

end Fleet
end Liu757

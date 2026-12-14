module

public import OPL.Liu757.HallPress

@[expose] public section

/-!
# Crossing pair: the two actual ghost bounds in either deletion direction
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


variable {C : Family α} {n : Fin 7}


namespace Nip
variable {p : Fleet α} {w : α} (h : p.Nip x y w)
local notation "B₁" => p.inset x y w
local notation "M₁" => p.across B₁
include h


lemma unmarked (e : Finset α) : {x,y} ∉ p.dye e p.d.board := by
  intro he
  have hb := Finset.mem_of_mem_erase ((Finset.mem_union.mp he).resolve_right h.outside)
  exact Finset.disjoint_left.mp (p.fore_disjoint hb) h.xt (by simp)

lemma spike (hn : n = 5 ∨ n = 6) (e : Finset α) :
    Spike (p.dye e p.d.board) M₁ {p.stern n,{w}} p.d.core {x,y} := by
  refine ⟨h.unmarked e,?_⟩
  have ht : ∃ i ∈ ({x,y} : Finset α), i ∈ p.stern n := by
    rcases hn with rfl|rfl
    · exact ⟨y,by simp,by simpa [stern] using h.yz⟩
    exact ⟨x,by simp,by simpa [stern] using h.xw⟩
  obtain ⟨i,hi,hs⟩ := ht
  exact ⟨i,hi,Finset.disjoint_left.mp p.dry (h.sub hi),subset_verts (Finset.mem_insert_self ..) hs⟩

lemma moveBill (hn : n = 5 ∨ n = 6) (he : e = p.left ∨ e = p.right) :
    p.sailing (p.dye e p.d.board) M₁ {p.stern n,{w}} {p.back n,{x,y,w}} n := by
  refine h.gain.launch hn he (Finset.mem_insert_self ..) ?_ ?_
  · intro g hg hh
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun e => hh (by simp [e]),hg⟩)
  intro i hi
  have hd : Disjoint ({p.stern n} : Family α) {{w}} := by
    have hne : p.stern n ≠ {w} := fun e => by have := p.rear2 n; simp [e] at this
    simp [hne]
  have hdeg := deg_union hd i
  rw [Finset.singleton_union] at hdeg
  have hx := p.nearby hn hi
  rw [h.change] at hx
  omega

lemma sharp (hn : n = 5 ∨ n = 6) (hr : Reduces M₁ P) :
    1 + 2 * (p.gone M₁ P).card + 4 * rips M₁ P ≤
      2 * (p.far P {x,y}).card + p.allowance n P ∧
      p.allowance n P ≤ (p.gone M₁ P).card + 1 := by
  obtain ⟨e,he,hsel⟩ := p.selectArm P
  have hv := h.moveBill hn he
  have hi := h.gain.inequality hn hr he hsel hv (c:=-1) (.inr ⟨rfl,h.spike hn e⟩)
  have hg := pos_union_le ({p.stern n} : Family α) {{w}} (verts (total P))
  rw [Finset.singleton_union] at hg
  have hs := upperBound (p.stern n) (verts (total P))
  have hw := upperBound ({w} : Finset α) (verts (total P))
  rw [p.rear2] at hs
  rw [Finset.card_singleton] at hw
  have ha := Voyage.slots hv hr.toPacking
  have hn' : ({p.back n,{x,y,w}} : Family α).card ≤ 2 := by
    simpa using Finset.card_insert_le (p.back n) ({{x,y,w}} : Family α)
  unfold allowance gone at *
  omega

lemma numbers (hr : Reduces M₁ P) :
    (p.gone M₁ P).card ≤ 2 * (p.far P {x,y}).card ∧
    (p.gone M₁ P).card ≤ 2 ∧ rips M₁ P = 0 := by
  have := h.sharp (n:=5) (.inl rfl) hr
  have := p.far_one hr.toPacking {x,y}
  omega

end Nip

end Fleet
end Liu757


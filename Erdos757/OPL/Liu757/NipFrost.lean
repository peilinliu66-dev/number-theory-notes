module

public import OPL.Liu757.NipArms

@[expose] public section

/-!
# Saturated links force physically remote contacts on both modified rows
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


lemma registered (hn : n = 5 ∨ n = 6) (hr : Reduces M₁ P)
    (hc : (p.gone M₁ P).card < p.allowance n P)
    (he : e ∈ ({p.back n,{x,y,w}} : Family α)) :
    ∃ i ∈ e, i ∉ verts p.d.core ∧ i ∉ ({x,y} : Finset α) ∧ ¬p.hot P i := by
  have hv := h.moveBill hn (e:=p.left) (.inl rfl)
  let A := native (p.ramp n) (verts p.d.core) P
  have hl : e ∈ links (p.ramp n) A := by
    by_contra hh
    have hm := Voyage.missed hv hr.toPacking he hh
    have hg : ({p.back n,{x,y,w}} : Family α).card ≤ 2 := by
      simpa using Finset.card_insert_le (p.back n) ({{x,y,w}} : Family α)
    rw [Finset.card_erase_of_mem he] at hm
    unfold allowance gone at *
    omega
  obtain ⟨i,hi,hi'⟩ := Finset.not_disjoint_iff.mp (mem_links.mp hl).2.2
  refine ⟨i,hi,Finset.disjoint_left.mp (native_disj ..) hi',?_,p.nativeCold hr.toPacking hi'⟩
  intro hx
  obtain ⟨F,hf,hf'⟩ := mem_total.mp (h.gain.essential hr)
  obtain ⟨g,hg,hj⟩ := mem_verts.mp hi'
  obtain ⟨D,hd,hg⟩ := mem_total.mp hg
  have ha := mem_native.mp hd
  have heq : F = D := by
    by_contra hh
    exact Finset.disjoint_left.mp (hr.disj hf ha.1 hh) (subset_verts hf' hx) (subset_verts hg hj)
  subst F
  have hs := ha.2 hf'
  rw [p.rampDel] at hs
  exact h.new hs

lemma frost (hn : n = 5 ∨ n = 6) (hr : Reduces M₁ P)
    (hc : (p.gone M₁ P).card < p.allowance n P) :
    ¬p.hot P w ∧ ∃ i ∈ p.stern n, i ∉ ({x,y} : Finset α) ∧ ¬p.hot P i := by
  obtain ⟨i,hi,_,hi',hh⟩ := h.registered hn hr hc (e:={x,y,w}) (by simp)
  obtain ⟨j,hj,hj',hn',hk⟩ := h.registered hn hr hc (e:=p.back n) (by simp)
  have heq : i = w := by simp at hi hi';tauto
  exact ⟨heq ▸ hh,j,(p.rearMeet hj' n).mp hj,hn',hk⟩

lemma noZero (hr : Reduces M₁ P) : 0 < (p.gone M₁ P).card := by
  by_contra! hh
  have hz : p.gone M₁ P = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨F,V₁,e,hf,ha,hh',hv⟩ := h.Zs
  have he : e ∈ p.jaws := by rcases hh' with rfl|rfl <;> simp [jaws]
  have hu := paint he (P:=P) (x:=x) (y:=y) (w:=w) (by simp [hz]) hv
  have ht : ∀ i ∈ p.Z, p.hot P i := by
    intro i hi
    exact p.runwayHot hr.toPacking hf (e:=∅) (fun g hg _ => savedSand
      (hf.forward.sub hg) (fun he => ha (he ▸ hg)) (by simp [hz])) hu hi (by simp)
  have hb := p.farCold (i:=y) (f:={x,y}) hr.toPacking
  have hb' : (p.far P {x,y}).card = 0 := by
    by_contra! he'
    exact hb (Nat.pos_of_ne_zero he') (by simp) (ht _ h.yz)
  have := h.sharp (n:=5) (.inl rfl) hr
  obtain ⟨i,hi,_,hx⟩ := (h.frost (n:=5) (.inl rfl) hr (by omega)).2
  exact hx (ht i (by simpa [stern] using hi))
end Nip

end Fleet
end Liu757


module

public import OPL.Liu757.NipFrost

@[expose] public section

/-!
# One removal cannot obstruct the two chosen access paths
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


lemma chilled (hr : Reduces M₁ P) (hi : i ∈ ({x,y} : Finset α)) : ¬p.hot P i := by
  apply p.farCold hr.toPacking _ hi
  have := h.numbers hr
  have := h.noZero hr
  omega

lemma blocked (hr : Reduces M₁ P) (hj : p.gone M₁ P = {g})
    (hf : Runway p.d.board U V F) (ha : {x,y,w} ∉ F)
    (he : e ∈ p.jaws) (hv : V ⊆ e) (hi : i ∈ U) (hi' : i ∈ ({x,y} : Finset α)) :
    g = e ∨ (g ∈ p.d.board ∧ g ≠ {x,y,w} ∧ i ∈ g) := by
  by_cases hx : g = e
  · left;exact hx
  have hu := paint he (P:=P) (x:=x) (y:=y) (w:=w) (by simp [hj,Ne.symm hx]) hv
  have H : ∀ t ∈ F, t ≠ g → t ∈ total P := fun t ht hs => savedSand (hf.forward.sub ht)
    (fun hn => ha (hn ▸ ht)) (by simp [hj,hs])
  have hg : g ∈ F := by
    by_contra hn
    exact h.chilled hr hi' (p.runwayHot hr.toPacking hf (e:=∅)
      (fun t ht _ => H t ht (fun h => hn (h ▸ ht))) hu hi (by simp))
  exact .inr ⟨hf.forward.sub hg,fun h => ha (h ▸ hg),
    Classical.byContradiction fun hn => h.chilled hr hi' (p.runwayHot hr.toPacking hf H hu hi hn)⟩

lemma twoLost (hr : Reduces M₁ P) : (p.gone M₁ P).card = 2 := by
  have h1 : (p.gone M₁ P).card ≠ 1 := by
    intro hj
    obtain ⟨g,hg⟩ := Finset.card_eq_one.mp hj
    obtain ⟨F,V₁,e,hf,ha,he,hv⟩ := h.Ws
    obtain ⟨D,V₂,e',hd,hb,he',hv'⟩ := h.Zs
    have hl : e ∈ p.jaws := by rcases he with rfl|rfl <;> simp [jaws]
    have hr' : e' ∈ p.jaws := by rcases he' with rfl|rfl <;> simp [jaws]
    have hx := h.blocked hr hg hf ha hl hv h.xw (by simp)
    have hy := h.blocked hr hg hd hb hr' hv' h.yz (by simp)
    rcases hx with heq'|⟨h1,h2,h3⟩ <;> rcases hy with heq|⟨h4,h5,h6⟩
    · have : e ≠ e' := by
        rcases he with rfl|rfl <;> rcases he' with rfl|rfl
        · exact Ne.symm p.lr
        · exact p.rs
        · exact Ne.symm p.lp
        exact p.ps
      exact this (heq'.symm.trans heq)
    · exact Finset.disjoint_left.mp p.separated' (heq'.symm ▸ hl) (Finset.mem_inter.mp h4).1
    · exact Finset.disjoint_left.mp p.separated' (heq.symm ▸ hr') (Finset.mem_inter.mp h1).1
    exact h2 (linear_eq p.ring.ok.l3 h1 h.paid h3 (by simp) h6 (by simp) h.ne)
  have := h.numbers hr
  have := h.noZero hr
  omega
end Nip

end Fleet
end Liu757


module

public import OPL.Liu757.ShelfEquality

@[expose] public section

/-!
# The new constraint is retained in every reduction; both markings cost at most two more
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


structure Gain (B C : Family α) (f : Finset α) : Prop extends p.Depot B C f where
  keep : f ∈ B
  tips : f ⊆ p.tips
  replace : ∀ g ∈ p.d.sand, g ∉ B → f ⊆ g
  addition : bill C B ≤ bill p.d.O p.d.sand + 2
  pair : f ∉ C → f.card = 2 ∧ ∀ g ∈ B ∩ C, ¬ f ⊆ g

namespace Gain
variable {p : Fleet α} {Δ : Family α} (h : p.Gain B C f)
include h

lemma mem : f ∈ p.across B := Finset.mem_union_right _ h.keep
lemma cleanM : Clean (p.across B) := (h.adm (.inl rfl)).clean
lemma cover (ht : IsTransversal (p.across B) T) : IsTransversal p.mid T := by
  rw [p.unroll]
  intro g hg
  rcases Finset.mem_union.mp hg with hg|hg
  · exact ht _ (Finset.mem_union_left _ hg)
  by_cases hb : g ∈ B
  · exact ht _ (Finset.mem_union_right _ hb)
  obtain ⟨i,hi⟩ := ht _ h.mem
  exact ⟨i,Finset.mem_inter.mpr ⟨h.replace g hg hb (Finset.mem_inter.mp hi).1,
    (Finset.mem_inter.mp hi).2⟩⟩

lemma rise : τ p.mid < τ (p.across B) := by
  obtain ⟨T,ht⟩ := h.cleanM.opt
  obtain ⟨i,hi⟩ := ht.1 _ h.mem
  rw [←ht.2]
  exact p.closedGate (h.cover ht.1) (Finset.not_disjoint_iff.mpr
    ⟨i,h.tips (Finset.mem_inter.mp hi).1,(Finset.mem_inter.mp hi).2⟩)

lemma essential (hr : Reduces (p.across B) P) : f ∈ total P := by
  by_contra hn
  have hs : total P ⊆ p.mid := fun g hg =>
    (Finset.mem_insert.mp (h.side (hr.sub hg))).resolve_left (fun he => hn (he ▸ hg))
  have := p.midClean.tau_mono hs
  have := h.rise
  have := hr.same
  omega

lemma price (he : e = p.left ∨ e = p.right) :
    2 ≤ pot (p.dye e C) (p.across B) := by
  have := h.rise
  have := h.smaller
  have := h.pay he
  have := h.addition
  have := p.oldPay
  have := p.d.src.high
  have := p.account
  unfold pot potOn at *
  omega

lemma shortener (e : Finset α) (hf : f ∉ p.dye e C) :
    f.card = 2 ∧ ∀ g ∈ p.across B ∩ p.dye e C, ¬ f ⊆ g := by
  obtain ⟨h2,hp⟩ := h.pair (fun he => hf (Finset.mem_union_right _ he))
  refine ⟨h2,?_⟩
  intro g hg hfg
  obtain ⟨hg,hq⟩ := Finset.mem_inter.mp hg
  have hx : g ∉ p.block := by
    intro hb
    obtain ⟨i,hi⟩ := h.cleanM _ h.mem
    exact Finset.disjoint_left.mp (p.fore_disjoint hb) (h.tips hi) (hfg hi)
  exact hp _ (Finset.mem_inter.mpr ⟨(Finset.mem_union.mp hg).resolve_left hx,
    (Finset.mem_union.mp hq).resolve_left (fun hh => hx (Finset.mem_of_mem_erase hh))⟩) hfg

lemma march (hn : n = 5 ∨ n = 6) (hr : Reduces (p.across B) P)
    (he : e = p.left ∨ e = p.right) (hsel : e ∈ total P → p.left ∈ total P ∧ p.right ∈ total P)
    (hv : p.sailing (p.dye e C) (p.across B) G Δ n)
    {c : ℤ} (hc : c = 6 ∨ (c = -1 ∧ Spike (p.dye e C) (p.across B) G p.d.core f)) :
    p.March (p.dye e C) (p.across B) G e f P c :=
  ⟨h.parade hn he hv (fun _ => h.shortener e),hr,h.side,hsel,h.new,.inr ⟨h.essential hr,hc⟩⟩

lemma inequality (hn : n = 5 ∨ n = 6) (hr : Reduces (p.across B) P)
    (he : e = p.left ∨ e = p.right) (hsel : e ∈ total P → p.left ∈ total P ∧ p.right ∈ total P)
    (hv : p.sailing (p.dye e C) (p.across B) G Δ n)
    {c : ℤ} (hc : c = 6 ∨ (c = -1 ∧ Spike (p.dye e C) (p.across B) G p.d.core f)) :
    6 + 6 * ((p.gone (p.across B) P).card : ℤ) + 12 * rips (p.across B) P ≤
      6 * (p.far P f).card + c + 3 * p.allowance n P + 2 * (pos G (verts (total P))).card := by
  have := h.price he
  have := (h.march hn hr he hsel hv hc).combined Finset.subset_union_left hn hv
  omega
end Gain

end Fleet
end Liu757


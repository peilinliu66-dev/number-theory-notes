module

public import OPL.Liu757.RefitBill

@[expose] public section

/-!
# The far piece cannot keep a whole endpoint pair separate; no loss away from the top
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


namespace Refit
variable {p : Fleet α} (h : p.Refit f)
local notation "B₁" => insert f p.d.sand
local notation "C₁" => insert f p.d.board
local notation "M₁" => p.across B₁
include h


lemma nextTo (hr : Reduces M₁ P) : (p.far P f).card = 0 := by
  by_contra hn
  have hf := Nat.pos_of_ne_zero hn
  have hh := Finset.card_le_one.mp (h.limits hr).2.1
  obtain ⟨n,hn,hs⟩ := h.pilot
  rcases hn with rfl|rfl
  · have hz : p.Z ⊆ f := by simpa [stern] using hs
    obtain ⟨E,hE⟩ := p.ring.w4.rev.runway (by rw [Finset.union_comm]; exact p.pick.j4)
    obtain ⟨F,hF⟩ := p.ring.w5.runway p.pick.j5
    exact p.ls (hh _ (h.alive hr hF hz (Finset.subset_insert p.d.point _) (p.marked (.inl rfl)) hf)
      _ (h.alive hr hE hz (Finset.subset_insert (p.d.ρ 3) _) (by simp [jaws,star]) hf))
  have hw : p.W ⊆ f := by simpa [stern] using hs
  obtain ⟨E,hE⟩ := p.ring.w1.rev.runway (by rw [Finset.union_comm]; exact p.pick.j1)
  obtain ⟨F,hF⟩ := p.ring.w2.runway p.pick.j2
  exact p.rp (hh _ (h.alive hr hE hw (Finset.subset_insert p.d.point _) (p.marked (.inr rfl)) hf)
    _ (h.alive hr hF hw (Finset.subset_insert (p.d.ρ 2) _) (by simp [jaws,port]) hf))

lemma noneGone (hr : Reduces M₁ P) : p.gone M₁ P = ∅ := Finset.card_eq_zero.mp
  (Nat.eq_zero_of_le_zero ((h.limits hr).1.trans (h.nextTo hr).le))

lemma liveArm (hr : Reduces M₁ P) : p.jaws ⊆ total P :=
  fun _ hg => retainedArm (f:=f) hg (by rw [h.noneGone hr];simp)

lemma liveSand (hr : Reduces M₁ P) : p.d.sand ⊆ total P :=
  fun _ hg => retainedSand (f:=f) hg (by rw [h.noneGone hr];simp)

lemma liveBoard (hr : Reduces M₁ P) : p.d.board ⊆ total P :=
  Finset.inter_subset_left.trans (h.liveSand hr)

lemma shore (hr : Reduces M₁ P) (hd : D ∈ P) (hg : g ∈ total P)
    (hi : i ∈ g) (hv : i ∈ verts D) : g ∈ D := by
  obtain ⟨J,hj,hg⟩ := mem_total.mp hg
  have hq : J = D := by
    by_contra hn
    exact Finset.disjoint_left.mp (hr.disj hj hd hn) (subset_verts hg hi) hv
  exact hq ▸ hg
end Refit

end Fleet
end Liu757


module

public import OPL.Liu757.RefitReturn

@[expose] public section

/-!
# No omission of the top is payable: the modified system itself is a piece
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


lemma prepare (hr : Reduces M₁ P) (he : e = p.left ∨ e = p.right) :
    p.March (p.dye e C₁) M₁ ∅ e f P 6 := by
  obtain ⟨n,hn,hs⟩ := h.pilot
  exact h.gain.march hn hr he (fun _ => ⟨h.liveArm hr (p.marked (.inl rfl)),h.liveArm hr (p.marked (.inr rfl))⟩)
    (h.travel hn hs he) (.inl rfl)

lemma noGhost (hr : Reduces M₁ P) (hd : D ∈ P) (hf : f ∈ D) :
    tally M₁ ∅ p.d.core D = 0 := by
  have ho : outer M₁ p.d.core D = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨hg,hi,hq'⟩ := mem_pos.mp hq
    obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp hg
    have he := (Finset.mem_insert.mp (h.whole hr hd hf hg)).resolve_right hn
    exact (Finset.mem_sdiff.mp hi).2 (p.keel (he ▸ hq'))
  rw [tally,ho]
  simp [pos]

lemma topPaid (hr : Reduces M₁ P) (hd : D ∈ P) (hf : f ∈ D) : p.d.top ∈ D := by
  by_contra hn
  have hh : D ∈ foreign (p.ramp 5) (verts p.d.core) P := by
    refine mem_foreign.mpr ⟨hd,?_⟩
    rw [p.rampDel]
    exact fun hx => h.clear (hx hf)
  have hs := (sub_total hd).trans hr.sub
  have he : M₁ = insert p.d.top D :=
    Finset.Subset.antisymm (h.whole hr hd hf) (Finset.insert_subset
      (Finset.mem_union_left _ (Finset.mem_insert_self ..)) hs)
  let Q' := p.dye p.left C₁
  have hprice := (h.prepare hr (.inl rfl)).price hh
  rw [debit,h.noGhost hr hd hf,ite_eq_right hn,ite_eq_left hf] at hprice
  have hτ : τ D = τ M₁ := (congrArg τ (h.equal hr hd hf)).symm.trans hr.same
  have hfee : bill Q' M₁ = fee Q' p.d.top + bill Q' D := by
    rw [he, bill,Finset.sum_insert hn];rfl
  have hq : 2 ≤ fee Q' p.d.top := by unfold fee; split_ifs <;> decide
  have hw := h.gain.price (.inl rfl)
  have := Finset.card_le_card (verts_mono hs)
  unfold pot potOn at *
  unfold Q' at *
  omega

lemma piece : Piece M₁ := by
  obtain ⟨P,hr⟩ := h.gain.cleanM.reduce
  obtain ⟨D,hd,hf⟩ := mem_total.mp (h.gain.essential hr)
  have hs := (h.whole hr hd hf).trans (Finset.insert_subset (h.topPaid hr hd hf) (Finset.Subset.refl D))
  exact Finset.Subset.antisymm ((sub_total hd).trans hr.sub) hs ▸ hr.piece _ hd
end Refit

end Fleet
end Liu757


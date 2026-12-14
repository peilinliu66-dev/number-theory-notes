module

public import OPL.Liu757.RefitSingle

@[expose] public section

/-!
# An intact frame must use the new exterior triple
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


local notation "Q₁" => p.dye p.left C₁

lemma signal : p.March Q₁ M₁ ∅ p.left f {M₁} 6 :=
  h.prepare ⟨h.piece.singleton, by rw [total_singleton], by rw [total_singleton]⟩ (.inl rfl)

lemma markedIn : p.left ∈ M₁ :=
  Finset.mem_union_left _ (Finset.mem_insert_of_mem (p.marked (.inl rfl)))

lemma casesFrame (ha : a.On Q₁ M₁) (hc : 0 < credit M₁ a.int) :
    p.d.point ∈ a.int ∨ f ∈ a.rows := by
  rcases h.signal.floats (Finset.Subset.refl _) _ ha with ht|hf|hm
  · exact .inl (p.mooringPoint h.signal.gate ha ht)
  · exact .inr hf
  have hv : 19 ≤ (pos M₁ a.int).card := by simpa only [show pos ∅ a.int = ∅ by simp [pos],
    Finset.card_empty, Nat.add_zero] using hm.2
  unfold credit at hc; omega

lemma maxTwo : (layout Q₁ M₁).card ≤ 2 := by
  let A := layout Q₁ M₁
  have h0 : (A.filter (fun L => p.d.point ∈ L)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro I hi J hj
    obtain ⟨hi,hx⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hy⟩ := Finset.mem_filter.mp hj
    exact by_contra fun hn => Finset.disjoint_left.mp ((chosen Q₁ M₁).1.disj hi hj hn) hx hy
  have hw {L : Finset α} (hi : L ∈ A.filter (fun L => p.d.point ∉ L)) :
      2 ≤ (f ∩ L).card := by
    obtain ⟨hi,hx⟩ := Finset.mem_filter.mp hi
    obtain ⟨hfit,hpos⟩ := chosen_scored hi
    obtain ⟨a,ha,rfl⟩ := hfit.frame
    exact a.weight ((h.casesFrame ha hpos).resolve_left hx)
  have h1 : (A.filter (fun L => p.d.point ∉ L)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro I hi J hj
    by_contra hn
    exact apart_two h.size.le ((chosen Q₁ M₁).1.disj (Finset.mem_filter.mp hi).1
      (Finset.mem_filter.mp hj).1 hn) (hw hi) (hw hj)
  rw [← Finset.card_filter_add_card_filter_not (fun L => p.d.point ∈ L)]
  exact Nat.add_le_add h0 h1

lemma intact : ∃ a : Frame α, a.On Q₁ M₁ ∧ f ∈ a.rows ∧ credit M₁ a.int = 2 := by
  by_contra hn
  have hcr {L : Finset α} (hi : L ∈ layout Q₁ M₁) : credit M₁ L ≠ 2 := by
    obtain ⟨hfit,hpos⟩ := chosen_scored hi
    obtain ⟨a,ha,rfl⟩ := hfit.frame
    rcases h.casesFrame ha hpos with hx|hf
    · exact not_intact ha h.signal.red h.markedIn (p.needle (.inl rfl)) hx
    exact fun hc => hn ⟨a,ha,hf,hc⟩
  have he : L Q₁ M₁ = (layout Q₁ M₁).card := by
    unfold L score
    rw [Finset.sum_congr (s₂:=layout Q₁ M₁) (g:=fun _ => (1:ℕ)) rfl
      (fun L hi => by
        have := (chosen_scored hi).1.max_credit
        have := (chosen_scored hi).2
        have := hcr hi
        omega)]
    simp
  have hp := h.gain.price (e:=p.left) (.inl rfl)
  have hx := h.signal.exposed (Finset.mem_singleton_self M₁)
    (Finset.mem_union_left _ (Finset.mem_insert_self ..)) h.markedIn
  have hv := h.maxTwo
  have hi : excess Q₁ M₁ = 2 := by unfold excess at *;omega
  obtain ⟨L,hl⟩ := Finset.card_pos.mp (show 0 < (layout Q₁ M₁).card by unfold excess at *;omega)
  have hg := h.signal.good (Finset.Subset.refl _) h.piece
  exact hcr hl ((hg.tight hi (chosen_scored hl).live).intact L (chosen_scored hl)).2
end Refit

end Fleet
end Liu757


module

public import OPL.Liu757.Tiller

@[expose] public section

/-!
# Using the corrected marked test at this hub, not an unconditional exclusion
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

lemma needle (he : e = p.left ∨ e = p.right) : p.d.point ∈ e := by
  rcases he with rfl|rfl <;> exact Finset.mem_insert_self ..

lemma low2 (hd : p.Gate D) : deg D (p.d.ρ 2) ≤ 2 := by
  have hs : D.filter (p.d.ρ 2 ∈ ·) ⊆ {p.d.top,p.port} := by
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact (p.lateral hd (Finset.mem_filter.mp hg).1).1 (Finset.mem_filter.mp hg).2
  exact (Finset.card_le_card hs).trans ((Finset.card_insert_le ..).trans (by simp))

lemma low3 (hd : p.Gate D) : deg D (p.d.ρ 3) ≤ 2 := by
  have hs : D.filter (p.d.ρ 3 ∈ ·) ⊆ {p.d.top,p.star} := by
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact (p.lateral hd (Finset.mem_filter.mp hg).1).2 (Finset.mem_filter.mp hg).2
  exact (Finset.card_le_card hs).trans ((Finset.card_insert_le ..).trans (by simp))

lemma pinned (hd : p.Gate D) (hv : p.d.top ∈ D) (hl : p.left ∈ D) (hr : p.right ∈ D) :
    deg D p.d.point = 3 := by
  have h' : fan D p.d.point = {p.d.top,p.left,p.right} := by
    apply Finset.Subset.antisymm (p.upper hd)
    intro f hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl|rfl|rfl
    · exact mem_fan.mpr ⟨hv,Finset.mem_insert_self ..⟩
    · exact mem_fan.mpr ⟨hl,p.needle (.inl rfl)⟩
    exact mem_fan.mpr ⟨hr,p.needle (.inr rfl)⟩
  rw [←inc_singleton]
  change (fan D p.d.point).card = 3
  rw [h']
  exact Finset.card_eq_three.mpr ⟨p.d.top,p.left,p.right,(fun hh => p.out (hh.symm ▸ p.marked (.inl rfl))),
    (fun hh => p.out (hh.symm ▸ p.marked (.inr rfl))),p.lr,rfl⟩

lemma guard (hd : p.Gate D) (he : e = p.left ∨ e = p.right) (hv : p.d.top ∈ D)
    (hl : p.left ∈ D) (hr : p.right ∈ D)
    (hh : Glow O D Q e) (hc : PairCompatible D) : False := by
  have h₂ : ∀ i ∈ p.d.top, i ≠ p.d.point → deg D i = 2 := by
    intro i hi hn
    have hge := hc.not_tip (subset_verts hv hi) hh.large
    apply Nat.le_antisymm _ hge
    simp only [top,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact (hn rfl).elim
    · exact p.low2 hd
    exact p.low3 hd
  obtain ⟨φ,hφ,hs,h0⟩ := hh.marked_test (p.needle he) (p.pinned hd hv hl hr)
    (mem_fan.mpr ⟨hv,Finset.mem_insert_self ..⟩) h₂
  have hsub : printRows φ f7 ⊆ D := Finset.Subset.trans hs Finset.inter_subset_left
  apply p.noHub (p.gate_mono hd hsub) (.inl ⟨φ,hφ,rfl⟩)
  · rw [←h0,print_deg hφ];exact Masts.people.2.1
  rw [print_card hφ];exact Masts.people.1

lemma markedBound (hD : p.Gate D) (he : e = p.left ∨ e = p.right)
    (hv : p.d.top ∈ D) (hl : p.left ∈ D) (hr : p.right ∈ D)
    (hred : e ∉ Q) (hl3 : IsL3 (D ∩ insert e Q)) (hc : Challenge Q D) (hg : Good Q D) :
    excess Q D ≤ 2 := by
  rcases hg.bound with hh|⟨hpot,hzero,hpc⟩
  · exact hh
  have hs := p.to3 (Finset.mem_insert_of_mem (p.marked he))
  have ha : e ∈ D := by rcases he with rfl|rfl <;> assumption
  exact (p.guard hD he hv hl hr ⟨⟨hc,hzero,hpot.ge⟩,ha,hred,hs,hl3,rfl⟩ hpc).elim

end Fleet
end Liu757

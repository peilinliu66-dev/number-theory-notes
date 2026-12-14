module

public import OPL.Liu757.VaultPair

@[expose] public section

/-!
# The five-row core, an oriented pair of opposite tips, and the covering comparison
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Masts

def head7 : Finset (Fin 7) := {1,2,3}
def tail7 : Finset (Fin 7) := {0,5,6}
def hinge (i : Fin 7) : Fin 7 := if i = 4 then 1 else i

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2048

lemma restore : ∀ S ∈ (Finset.univ : Finset (Fin 7)).powerset,
    ¬ Disjoint S head7 → ¬ Disjoint S tail7 →
      ∃ U ∈ (Finset.univ : Finset (Fin 7)).powerset, IsTransversal f7 U ∧
        U.card ≤ S.card + 1 ∧ ∀ i, i ≠ 0 → hinge i ∈ S → i ∈ U := by
  unfold IsTransversal
  simp only [Finset.not_disjoint_iff]
  decide +kernel

lemma people : f7.card = 5 ∧ deg f7 0 = 3 ∧ ∀ i, i ≠ 0 → deg f7 i = 2 := by
  decide +kernel

end Masts

/-- Labels 1,2 form the first column, 3,4 the second, 5,6 the
third; 0 is the hub. The first merge sends 4 to 1, reusing 0 as a leaf. -/
structure Dock (α : Type*) [DecidableEq α] where
  O : Family α
  E : Family α
  Q : Family α
  Z : Finset α
  ρ : Fin 7 → α
  src : Glow O E Q Z
  inj : Function.Injective ρ
  sub : printRows ρ f7 ⊆ E ∩ O
  full : ∀ i, deg E (ρ i) = 3

namespace Dock
attribute [local irreducible] f7
variable (d : Dock α)
abbrev core := printRows d.ρ f7
abbrev land := d.E \ d.core
abbrev top : Finset α := {d.ρ 1,d.ρ 2,d.ρ 3}
abbrev foot : Finset α := {d.ρ 0,d.ρ 5,d.ρ 6}
abbrev fixed := ({d.top,d.foot} : Family α)
abbrev collapse := fuse (d.ρ 4) (d.ρ 1)

lemma nodup {i j : Fin 7} (h : i ≠ j) : d.ρ i ≠ d.ρ j := d.inj.ne h
@[simp] lemma same {i j : Fin 7} : d.ρ i = d.ρ j ↔ i = j := d.inj.eq_iff
lemma inside : d.core ⊆ d.E := d.sub.trans Finset.inter_subset_left
lemma green : d.core ⊆ d.O := d.sub.trans Finset.inter_subset_right
lemma five : d.core.card = 5 := (print_card d.inj _).trans Masts.people.1
lemma names : verts d.core = Finset.univ.image d.ρ := by rw [core,verts_print,Folds.all]
lemma seven : (verts d.core).card = 7 := by
  rw [d.names,Finset.card_image_of_injective _ d.inj];simp
lemma loc (i : Fin 7) : d.ρ i ∈ verts d.core := by
  rw [d.names];exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
lemma low {i : Fin 7} (hi : i ≠ 0) : d.ρ i ∈ endsC d.core :=
  mem_endsC.mpr ⟨d.loc i,(print_deg d.inj f7 i).trans (Masts.people.2.2 _ hi)⟩
lemma no_hub (he : e ∈ d.land) : d.ρ 0 ∉ e := by
  intro hh
  have hv := deg_pos (subset_verts he hh)
  have hc := deg_split d.inside (d.ρ 0)
  rw [d.full,show deg d.core (d.ρ 0) = 3 from (print_deg d.inj _ _).trans Masts.people.2.1] at hc
  unfold land at hv
  omega
lemma one {i : Fin 7} (hi : i ≠ 0) : deg d.land (d.ρ i) = 1 := by
  have := deg_split d.inside (d.ρ i)
  rw [d.full,(mem_endsC.mp (d.low hi)).2] at this
  unfold land;omega
lemma root {i : Fin 7} (hi : i ≠ 0) : ∃ I, Pendant d.land I (d.ρ i) :=
  pendant_iff.mpr (d.one hi)
lemma head : d.top = Masts.head7.image d.ρ := by simp [top,Masts.head7]
lemma tail : d.foot = Masts.tail7.image d.ρ := by simp [foot,Masts.tail7]
lemma head3 : d.top.card = 3 := Finset.card_eq_three.mpr
  ⟨d.ρ 1,d.ρ 2,d.ρ 3,d.nodup (show (1:Fin 7) ≠ 2 by decide),d.nodup (by decide),d.nodup (by decide),rfl⟩
lemma tail3 : d.foot.card = 3 := Finset.card_eq_three.mpr
  ⟨d.ρ 0,d.ρ 5,d.ρ 6,d.nodup (show (0:Fin 7) ≠ 5 by decide),d.nodup (by decide),d.nodup (by decide),rfl⟩
lemma cross : Disjoint d.top d.foot := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  simp only [top,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl <;> simp [foot] at hj
lemma apart : d.top ≠ d.foot := by
  intro hh
  have := d.cross
  rw [hh,Finset.disjoint_self_iff_empty] at this
  have he := d.tail3
  rw [this,Finset.card_empty] at he;omega
lemma internal : verts d.fixed ⊆ verts d.core := by
  intro i hi
  obtain ⟨e,he,hi⟩ := mem_verts.mp hi
  simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl <;> simp only [top,foot,Finset.mem_insert,Finset.mem_singleton] at hi <;>
    rcases hi with rfl|rfl|rfl <;> apply d.loc
end Dock
end Liu757

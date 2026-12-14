module

public import OPL.Liu757.Sting

@[expose] public section

/-!
# Pointwise charges in the actual reduced family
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


def far (P : Collection α) (f : Finset α) : Collection α :=
  P.filter fun D => f ∈ D ∧ Disjoint (verts D) p.d.top

def emptyTip (P : Collection α) : ℕ := if p.d.top ∈ total P then 0 else 1

def light (P : Collection α) (e : Finset α) : ℤ := if e ∈ total P then 0 else 6

structure March (Q M G : Family α) (e f : Finset α) (P : Collection α) (c : ℤ) : Prop extends
    p.Parade Q M G e f where
  rd : Reduces M P
  side : M ⊆ insert f p.mid
  selected : e ∈ total P → p.left ∈ total P ∧ p.right ∈ total P
  outside : f ∉ p.d.sand
  claim : (f ∉ M ∧ c = 0) ∨ (f ∈ total P ∧ (c = 6 ∨ (c = -1 ∧ Spike Q M G p.d.core f)))

namespace March
variable {p : Fleet α} {c : ℤ} (h : p.March Q M G e f P c)
include h

lemma stored (hd : D ∈ P) : D ⊆ M := (sub_total hd).trans h.rd.sub

lemma both (hd : D ∈ P) (ht : p.d.top ∈ D) (he : e ∈ total P) :
    p.left ∈ D ∧ p.right ∈ D := by
  have hx : p.d.point ∈ verts D := subset_verts ht (Finset.mem_insert_self ..)
  obtain ⟨hl,hr⟩ := h.selected he
  exact ⟨h.rd.toPacking.used hd hl hx (p.needle (.inl rfl)),
    h.rd.toPacking.used hd hr hx (p.needle (.inr rfl))⟩

lemma exposed (hd : D ∈ P) (ht : p.d.top ∈ D) (he : e ∈ D) : excess Q D ≤ 2 := by
  obtain ⟨hl,hr⟩ := h.both hd ht (sub_total hd he)
  have hs := h.stored hd
  have hp := h.rd.piece D hd
  exact p.markedBound (h.free hs) h.mark ht hl hr h.red (h.wax hs) (h.ch hs hp) (h.good hs hp)

lemma touching {n : Fin 7} (hd : D ∈ foreign (p.ramp n) (verts p.d.core) P) :
    f ∈ D ∨ ¬ Disjoint (verts D) p.d.top := by
  obtain ⟨hd,hb⟩ := mem_foreign.mp hd
  rw [p.rampDel] at hb
  obtain ⟨g,hg,hn⟩ := Finset.not_subset.mp hb
  rcases Finset.mem_insert.mp (h.side (h.stored hd hg)) with rfl|ha
  · exact .inl hg
  rw [p.unroll] at ha
  exact .inr (fun hd => p.fouls ((Finset.mem_union.mp ha).resolve_right hn) (hd.mono_left (subset_verts hg)))

lemma light_eq (hd : D ∈ P) (ht : p.d.top ∈ D) :
    (if e ∈ D then (0:ℤ) else 6) = light P e := by
  have hiff : e ∈ D ↔ e ∈ total P :=
    ⟨fun h' => sub_total hd h',fun he => h.rd.toPacking.used hd he
      (subset_verts ht (show p.d.point ∈ p.d.top from Finset.mem_insert_self ..)) (p.needle h.mark)⟩
  simp only [light,hiff]

lemma price {n : Fin 7} (hd' : D ∈ foreign (p.ramp n) (verts p.d.core) P) :
    debit Q M G p.d.core D ≤
      6 + (if p.d.top ∈ D then light P e else 0) + (if f ∈ D then c else 0) := by
  have hd := (mem_foreign.mp hd').1
  have hs := h.stored hd
  have hp := h.rd.piece D hd
  have hg := h.good hs hp
  have hv := h.floats hs
  by_cases hk : f ∈ D ∧ c = -1
  · have ha := (h.claim.resolve_left (fun h' => h'.1 (hs hk.1))).2
    have hb := (ha.resolve_left (by omega)).2
    have hc := p.sting hs (h.free hs) hv hg h.mark h.red (h.pair (hs hk.1) hb.red _ hs hk.1 hp) hb hk.1
    by_cases ht : p.d.top ∈ D
    · rw [ite_eq_left hk.1,ite_eq_left ht,←h.light_eq hd ht]
      simp only [ht,not_true_eq_false,or_false] at hc
      omega
    rw [ite_eq_left hk.1,ite_eq_right ht]
    rw [ite_eq_left (Or.inr ht)] at hc
    omega
  have hc : special Q D f ≤ (if f ∈ D then c else (0:ℤ)) := by
    unfold special
    by_cases hh : f ∈ D
    · have hq := (h.claim.resolve_left (fun h' => h'.1 (hs hh))).2
      rw [ite_eq_left hh,hq.resolve_right (fun h' => hk ⟨hh,h'.1⟩)]
      split <;> decide
    simp [hh]
  by_cases ht : p.d.top ∈ D
  · have hl := p.weighted hs (h.free hs) hv hg h.mark h.red (h.exposed hd ht) ht
    rw [ite_eq_left ht,←h.light_eq hd ht]
    omega
  rw [ite_eq_right ht]
  have hge := special_ge Q D f
  by_cases ha : excess Q D ≤ 2
  · have := p.ballast_rate hs (h.free hs) hv ht ha
    omega
  obtain ⟨hpot,hz,hpc⟩ := hg.bound.resolve_left ha
  rcases h.touching hd' with hf|hy
  · have hc' := (h.claim.resolve_left (fun h' => h'.1 (hs hf))).2.resolve_right (fun h' => hk ⟨hf,h'.1⟩)
    rw [ite_eq_left hf,hc']
    unfold debit;omega
  have := h.vacant hs hp ht hy hpot hz hpc
  omega

end March

end Fleet
end Liu757


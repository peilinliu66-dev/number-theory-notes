module

public import OPL.Liu757.March

@[expose] public section

/-!
# Summation over the pieces with a new constraint or rim incidence
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


lemma Packing.tied (hp : Packing P) (f : Finset α) : (P.filter (f ∈ ·)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro D hd J hj
  obtain ⟨hd,hdf⟩ := Finset.mem_filter.mp hd
  obtain ⟨hj,hjf⟩ := Finset.mem_filter.mp hj
  by_contra h
  exact Finset.disjoint_left.mp (hp.edges hd hj h) hdf hjf

lemma Packing.share (hp : Packing P) (f : Finset α) (c : ℤ) :
    ∑ D ∈ P, (if f ∈ D then c else 0) = if f ∈ total P then c else 0 := by
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  by_cases hh : f ∈ total P
  · obtain ⟨D,hd,hf⟩ := mem_total.mp hh
    have h₁ := hp.tied f
    have h₂ := Finset.card_pos.mpr (show (P.filter (f ∈ ·)).Nonempty from
      ⟨D,Finset.mem_filter.mpr ⟨hd,hf⟩⟩)
    rw [ite_eq_left hh,Nat.le_antisymm h₁ h₂]
    simp
  rw [ite_eq_right hh,Finset.filter_eq_empty_iff.mpr (fun _ hd hf => hh (sub_total hd hf))]
  simp

lemma Packing.appear (hp : Packing P) (ht : ∀ D ∈ P, ¬ Disjoint (verts D) T) :
    P.card ≤ T.card := by
  classical
  have hh : ∀ D ∈ P, ∃ x, x ∈ verts D ∧ x ∈ T := fun D hd =>
    Finset.not_disjoint_iff.mp (ht D hd)
  by_cases hem : P.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hem]
  obtain ⟨D,hd⟩ := hem
  haveI : Nonempty α := ⟨(hh D hd).choose⟩
  choose! f hf hg using hh
  refine Finset.card_le_card_of_injOn f (fun _ hd => hg _ hd) ?_
  intro D hd J hj he
  by_contra hn
  exact Finset.disjoint_left.mp (hp.disj hd hj hn) (hf _ hd) (he.symm ▸ hf J hj)

namespace Fleet
variable (p : Fleet α)
open Dock
attribute [local irreducible] f7

lemma far_one (hp : Packing P) (f : Finset α) : (p.far P f).card ≤ 1 :=
  (Finset.card_le_card (show p.far P f ⊆ P.filter (f ∈ ·) from fun _ hd =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1,(Finset.mem_filter.mp hd).2.1⟩)).trans
    (hp.tied f)

namespace March
variable {p : Fleet α} {c : ℤ} (h : p.March Q M G e f P c)
include h

lemma count (n : Fin 7) : (foreign (p.ramp n) (verts p.d.core) P).card ≤
    1 + 2 * p.emptyTip P + (p.far P f).card := by
  let R := foreign (p.ramp n) (verts p.d.core) P \ p.far P f
  have hs : R ⊆ P := Finset.sdiff_subset.trans (foreign_filter ..)
  have hh : ∀ D ∈ R, ¬ Disjoint (verts D) p.d.top := by
    intro D hd
    obtain ⟨hd,hf⟩ := Finset.mem_sdiff.mp hd
    exact fun ht => hf (Finset.mem_filter.mpr ⟨(mem_foreign.mp hd).1,
      (h.touching hd).resolve_right (not_not.mpr ht),ht⟩)
  refine le_trans Finset.card_le_card_sdiff_add_card (Nat.add_le_add_right ?_ _)
  change R.card ≤ _
  by_cases ht : p.d.top ∈ total P
  · have hb : R ⊆ P.filter (p.d.top ∈ ·) := by
      intro D hd
      obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp (hh D hd)
      exact Finset.mem_filter.mpr ⟨hs hd,h.rd.toPacking.used (hs hd) ht hi hj⟩
    exact ((Finset.card_le_card hb).trans (h.rd.toPacking.tied _)).trans (Nat.le_add_right ..)
  have hr := (h.rd.toPacking.mono hs).appear hh
  rw [p.d.head3] at hr
  simpa [emptyTip,ht] using hr

lemma totalPrice (n : Fin 7) :
    ∑ D ∈ foreign (p.ramp n) (verts p.d.core) P, debit Q M G p.d.core D ≤
      6 * (1 + 2 * (p.emptyTip P : ℤ) + (p.far P f).card) + light P e + c := by
  let R := foreign (p.ramp n) (verts p.d.core) P
  have hs : R ⊆ P := foreign_filter ..
  have hp := h.rd.toPacking.mono hs
  have hsum := Finset.sum_le_sum (s:=R) (fun D hd => h.price hd)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    hp.share,hp.share] at hsum
  have hf : (if f ∈ total R then c else 0) = c := by
    rcases h.claim with ⟨_,rfl⟩|⟨ha,_⟩
    · simp
    obtain ⟨D,hd,hf⟩ := mem_total.mp ha
    have hb : D ∈ R := mem_foreign.mpr ⟨hd,by rw [p.rampDel];exact fun h' => h.outside (h' hf)⟩
    exact ite_eq_left (sub_total hb hf)
  rw [hf] at hsum
  have hr : R.card ≤ 1 + 2 * p.emptyTip P + (p.far P f).card := h.count n
  have hx : 0 ≤ light P e := by unfold light;split <;> decide
  change ∑ D ∈ R, debit Q M G p.d.core D ≤ _
  split at hsum <;> omega
end March

end Fleet
end Liu757


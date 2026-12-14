module

public import OPL.Liu757.Voyage

@[expose] public section

/-!
# The transport balance, with simultaneous charges for missing rows and isolates
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Voyage
variable {σ : Finset α → Finset α} {Δ : Family α} (h : Voyage O E Q M C G A σ Δ)
include h

lemma weight (hp : Reduces M P) (hg : ∀ D ∈ native E (verts C) P, Good O D) :
    6 * pot Q M + 6 * (bill Q (M \ total P) : ℤ) + 12 * (verts M \ verts (total P)).card ≤
      (∑ D ∈ foreign E (verts C) P, debit Q M G C D) +
      3 * (((((M \ A) \ total P).card + Δ.card) - 1 : ℕ) : ℤ) +
      2 * (pos (M \ total P) (verts (total P) \ verts C)).card +
      2 * (pos G (verts (total P))).card := by
  have hh := hp.account Q G C
  have ht : (∑ D ∈ native E (verts C) P, debit Q M G C D) +
      (∑ D ∈ foreign E (verts C) P, debit Q M G C D) = ∑ D ∈ P, debit Q M G C D :=
    Finset.sum_filter_add_sum_filter_not ..
  rw [←ht] at hh
  have hn := Finset.sum_le_sum (s:=native E (verts C) P) fun D hd =>
    h.rate (mem_native.mp hd).2 ((sub_total (mem_native.mp hd).1).trans hp.sub)
      (hp.piece D (mem_native.mp hd).1) (hg D hd)
  rw [←Finset.mul_sum,←Nat.cast_sum] at hn
  change _ ≤ 3 * (assignments E (native E (verts C) P) : ℤ) at hn
  have := h.slots hp.toPacking
  omega

lemma bound (hp : Reduces M P) (hg : ∀ D ∈ native E (verts C) P, Good O D)
    (hm : Admiss Q M) (ha : verts A ⊆ verts C) :
    6 * pot Q M + 6 * (bill Q (M \ total P) : ℤ) + 12 * (verts M \ verts (total P)).card ≤
      (∑ D ∈ foreign E (verts C) P, debit Q M G C D) +
      3 * (((((M \ A) \ total P).card + Δ.card) - 1 : ℕ) : ℤ) +
      6 * (((M \ A) \ total P).card : ℤ) + 2 * (pos G (verts (total P))).card := by
  have := h.weight hp hg
  have := erasing_bound hm ha P
  omega

lemma travel (hd : Disjoint I (verts C)) (hi : Fits O E I) : migrants M G C I :=
  ⟨hd,(h.fromOld.strict hi).trans (h.outside hd)⟩

end Voyage

lemma Packing.unique_visitor (hp : Packing P) (hz : ∀ D ∈ P, D ∈ R ↔ x ∈ verts D) :
    (P ∩ R).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro D hd F hf
  obtain ⟨hd,ha⟩ := Finset.mem_inter.mp hd
  obtain ⟨hf,hb⟩ := Finset.mem_inter.mp hf
  by_contra hn
  exact Finset.disjoint_left.mp (hp.disj hd hf hn) ((hz _ hd).mp ha) ((hz _ hf).mp hb)

lemma Packing.one_extra (hp : Packing P) (hs : R ⊆ P) (x : α)
    (w : Family α → ℤ) (k : ℤ) (hl : 0 ≤ k)
    (hw : ∀ D ∈ R, w D ≤ 6 + k) (h0 : ∀ D ∈ R, x ∉ verts D → w D ≤ 6) :
    (∑ D ∈ R, w D) ≤ 6 * (R.card : ℤ) + k := by
  by_cases he : ∃ D ∈ R, x ∈ verts D
  · obtain ⟨D,hd,hx⟩ := he
    have ht : ∀ F ∈ R.erase D, w F ≤ 6 := by
      intro F hf
      obtain ⟨hne,hf⟩ := Finset.mem_erase.mp hf
      exact h0 _ hf fun hy => Finset.disjoint_left.mp (hp.disj (hs hf) (hs hd) hne) hy hx
    have hh := Finset.sum_le_sum ht
    rw [Finset.sum_const,nsmul_eq_mul] at hh
    have := Finset.card_erase_add_one hd
    rw [←Finset.add_sum_erase R w hd]
    have := hw D hd
    omega
  have ht := Finset.sum_le_sum (s:=R) fun D hd => h0 D hd (fun hx => he ⟨D,hd,hx⟩)
  rw [Finset.sum_const,nsmul_eq_mul] at ht
  omega

end Liu757

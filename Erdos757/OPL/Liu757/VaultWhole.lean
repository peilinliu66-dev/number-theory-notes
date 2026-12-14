module

public import OPL.Liu757.VaultJoint

@[expose] public section

/-!
# The uncompressed comparison would force an intact block
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B M Q K H J : Family α} {P S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m : ℕ}



variable {u v i l : α}


namespace Vault.Sound
variable {d : Vault α} (h : d.Sound) (hp : Reduces d.M P)
include h hp

lemma hinge : P.card ≥ 1 + 2 * d.a P + d.j P + d.c := by
  have hs := (h.muster hp).2.2.2
  rwa [h.only hp] at hs

lemma survived (hc : d.c = 0) (hs : P.card ≤ 1 + d.a P) :
    Piece d.M := by
  obtain ⟨hb,_,_,_⟩ := h.muster hp
  have hh := h.hinge hp
  have he := h.refund P
  have hf : d.M = total P := Finset.Subset.antisymm
    (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))) hp.sub
  obtain ⟨D,hd⟩ := Finset.card_eq_one.mp (show P.card = 1 by omega)
  rw [hd,total_singleton] at hf
  rw [hf]
  exact hp.piece D (by simp [hd])

omit hp in
lemma centered (hc : d.c = 0) (hs : Piece d.M)
    (hz : ∀ I, Scored d.Q d.M I → d.x ∈ I ∨ migrants d.M d.G d.C I) :
    ∃ I, Intact d.Q d.M I ∧ d.x ∈ I := by
  have hn := h.tail.fails (by rw [h.s2];decide)
  have hb := (h.ih d.M (Finset.Subset.refl _) hs).bound.resolve_right (fun hh => hn hh.2.2)
  have hl : 2 ≤ Liu757.L d.Q d.M := by
    have := h.high
    unfold excess at hb
    omega
  have hj : ∀ I ∈ layout d.Q d.M, d.x ∈ I := by
    intro I hi
    have ha := chosen_scored hi
    refine (hz _ ha).resolve_right ?_
    rintro ⟨_,hk⟩
    have := h.ghost I
    have := ha.2
    unfold credit at *
    omega
  rcases (layout d.Q d.M).eq_empty_or_nonempty with he|⟨I,hi⟩
  · simp [Liu757.L,score,he] at hl
  have he : layout d.Q d.M = {I} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hi,?_⟩
    intro J hJ
    by_contra hn
    exact Finset.disjoint_left.mp ((chosen d.Q d.M).1.disj hJ hi hn) (hj J hJ) (hj I hi)
  have hl' : Liu757.L d.Q d.M = credit d.M I := by simp [Liu757.L,he,score]
  have hf := (chosen_scored hi).1
  have := hf.max_credit
  exact ⟨I,⟨hf,by omega⟩,hj I hi⟩

lemma tight_count (hc : d.c = 1) :
    d.j P = 0 ∧ P.card = 2 + 2 * d.a P ∧ d.L ∈ total P ∧ d.old ⊆ total P := by
  obtain ⟨hb,_,hj,_⟩ := h.muster hp
  have hh := h.hinge hp
  have hl := h.count_R hp
  rw [h.only hp] at hl
  exact ⟨by omega,by omega,lost_eq.mp hb,
    Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (show d.j P = 0 by omega))⟩
end Vault.Sound
end Liu757

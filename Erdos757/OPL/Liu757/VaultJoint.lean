module

public import OPL.Liu757.VaultMeter

@[expose] public section

/-!
# Equality in the removed-row count does not split a component
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B M Q K H J : Family α} {P S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m : ℕ}



variable {u v i l : α}


namespace Vault.Sound
variable {d : Vault α} (h : d.Sound) (hp : Reduces d.M P)
include h hp

lemma prices : (2 : ℤ) + 2 * ((d.j P + d.a P : ℕ) : ℤ) ≤ ∑ B ∈ P, (pot d.Q B : ℤ) := by
  rw [hp.pot]
  have hb := bill_lower d.Q (d.M \ total P)
  rw [h.refund] at hb
  have := h.high
  omega

lemma one_recipient (hc : d.c = 0) (hj : d.j P = 1) :
    ∃ D ∈ P, 3 ≤ (outer d.M d.C D).card := by
  by_contra! hn
  have h0 : ∀ D ∈ P, tally d.M d.G d.C D ≤ 2 := by
    intro D hd
    unfold tally
    have := h.ghost (verts D \ verts d.C)
    have := hn D hd
    omega
  have hr := h.only hp
  have hd : ∀ D ∈ P, ¬ D ⊆ del d.E (verts d.C) := fun D he =>
    (mem_foreign.mp (show D ∈ d.R P by rw [hr];exact he)).2
  have hh : ∀ D ∈ P, 6 * pot d.Q D ≤ 6 + (6 : ℤ) := by
    intro D hD
    have hc' := h.rate D ((sub_total hD).trans hp.sub) (hp.piece _ hD) (hd D hD)
    have := h0 D hD
    unfold debit at hc'
    omega
  have hk : ∀ D ∈ P, d.x ∉ verts D → 6 * pot d.Q D ≤ (6 : ℤ) := by
    intro D hD hnot
    have hc' := h.basic D ((sub_total hD).trans hp.sub) (hp.piece _ hD) (hd D hD) hnot
    have := h0 D hD
    unfold debit at hc'
    omega
  have ha := hp.toPacking.one_extra (Finset.Subset.refl P) d.x (fun D => 6 * pot d.Q D) 6
    (by decide) hh hk
  rw [←Finset.mul_sum] at ha
  have hm := h.count_R hp
  rw [hr] at hm
  have := (h.muster hp).1
  have := h.prices hp
  omega

lemma wholly (hc : d.c = 0) (he : e ∈ d.old \ total P) : ∃ D ∈ P, e ⊆ verts D := by
  have hj : d.j P = 1 := by
    have hv : 0 < d.j P := Finset.card_pos.mpr ⟨e,he⟩
    have := (h.muster hp).2.2.1
    omega
  obtain ⟨D,hd,hu⟩ := h.one_recipient hp hc hj
  have ht : outer d.M d.C D ⊆ ({e} : Family α) ×ˢ (e ∩ verts D) := by
    intro p hv
    obtain ⟨ha,hb,hy⟩ := mem_pos.mp hv
    obtain ⟨hpx,hpc⟩ := Finset.mem_sdiff.mp hb
    have hnot : p.1 ∉ total P := fun hh => (Finset.mem_sdiff.mp ha).2
      (hp.toPacking.used hd hh hpx hy)
    have hmem : p.1 ∈ d.old \ total P :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ha).1,
        fun hh => hpc (h.pts (subset_verts hh hy))⟩,hnot⟩
    have heq := Finset.card_le_one_iff.mp hj.le hmem he
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr heq,Finset.mem_inter.mpr
      ⟨heq ▸ hy,hpx⟩⟩
  have hlt := hu.trans (Finset.card_le_card ht)
  rw [Finset.card_product,Finset.card_singleton,one_mul] at hlt
  have hs := h.admiss.size _ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).1
  exact ⟨D,hd,Finset.inter_eq_left.mp
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hs.trans hlt))⟩

lemma connected_rows (hc : d.c = 0) :
    ∀ e ∈ d.M, e ≠ d.V ∨ d.V ∈ total P → ∃ D ∈ P, e ⊆ verts D := by
  intro e he hn
  by_cases ht : e ∈ total P
  · obtain ⟨D,hd,hm⟩ := mem_total.mp ht
    exact ⟨D,hd,fun _ hx => subset_verts hm hx⟩
  refine h.wholly hp hc (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨he,?_⟩,ht⟩)
  intro hs
  rcases Finset.mem_insert.mp hs with heq|hh
  · exact ht (heq.symm ▸ (hn.resolve_left (fun hne => hne heq)))
  rw [Finset.mem_singleton.mp hh] at ht
  exact ht (lost_eq.mp (h.muster hp).1)
end Vault.Sound
end Liu757

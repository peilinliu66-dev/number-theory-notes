module

public import OPL.Liu757.Vault

@[expose] public section

/-!
# At most one old row can be dropped; the leaf-row stays
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B M Q K H J : Family α} {P S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m : ℕ}



variable {u v i l : α}


namespace Vault.Sound
variable {d : Vault α} (h : d.Sound) (hp : Reduces d.M P)
include h hp

lemma count_R : (d.R P).card ≤ 2 + 2 * d.a P + d.b P := by
  let X := if d.V ∈ total P then {d.x} else d.V
  let Y := if d.L ∈ total P then {d.l} else d.L.erase d.l
  have hx : X.card = 1 + 2 * d.a P := by
    by_cases hv : d.V ∈ total P <;> simp [X,hv,a,lost,h.s1]
  have hy : Y.card = 1 + d.b P := by
    by_cases hl : d.L ∈ total P
    · simp [Y,hl,b,lost]
    rw [show Y = d.L.erase d.l from if_neg hl,b,lost_one.mpr hl]
    have := Finset.card_erase_add_one h.tail.tip
    rw [h.s2] at this;omega
  have hh : ∀ D ∈ d.R P, (verts D ∩ (X ∪ Y)).Nonempty := by
    intro D hd
    obtain ⟨hd,hn⟩ := mem_foreign.mp hd
    obtain ⟨I,hI,hk⟩ := Finset.not_subset.mp hn
    have he := (sub_total hd hI)
    obtain ⟨i,hi,hv⟩ := Finset.not_disjoint_iff.mp (h.visible I (hp.sub he) hk)
    have hv' := subset_verts hI hi
    rcases Finset.mem_union.mp hv with hx|hy
    · by_cases ht : d.V ∈ total P
      · have hv := hp.toPacking.used hd ht hv' hx
        exact ⟨d.x,Finset.mem_inter.mpr ⟨subset_verts hv h.main,Finset.mem_union_left _
          (by simp [X,ht])⟩⟩
      exact ⟨i,Finset.mem_inter.mpr ⟨hv',Finset.mem_union_left _ (by simpa [X,ht] using hx)⟩⟩
    by_cases ht : d.L ∈ total P
    · have hv := hp.toPacking.used hd ht hv' hy
      exact ⟨d.l,Finset.mem_inter.mpr ⟨subset_verts hv h.tail.tip,Finset.mem_union_right _
        (by simp [Y,ht])⟩⟩
    have hne : i ≠ d.l := fun hh => ht (h.tail.only (hp.sub he) (hh ▸ hi) ▸ he)
    exact ⟨i,Finset.mem_inter.mpr ⟨hv',Finset.mem_union_right _ (by simp [Y,ht,hy,hne])⟩⟩
  have hz := Finset.sum_le_sum (s:=d.R P) fun D hd =>
    Nat.succ_le_iff.mpr (Finset.card_pos.mpr (hh D hd))
  have he : (d.R P : Set (Family α)).PairwiseDisjoint (fun D => verts D ∩ (X ∪ Y)) := by
    intro D hd F hf hn
    exact (hp.disj (mem_foreign.mp hd).1 (mem_foreign.mp hf).1 hn).mono
      Finset.inter_subset_left Finset.inter_subset_left
  rw [Finset.sum_const,smul_eq_mul,show Nat.succ 0 = 1 from rfl,mul_one,
    ← Finset.card_biUnion he] at hz
  have hk : (d.R P).card ≤ X.card + Y.card := hz.trans ((Finset.card_le_card
    (Finset.biUnion_subset.mpr fun D _ => Finset.inter_subset_right)).trans (Finset.card_union_le ..))
  omega

lemma ledger :
    12 + 12 * (d.j P + d.a P + d.b P : ℕ) + 12 * d.r P ≤
      6 * (d.R P).card + (6 - 6 * d.c) + 3 * (d.j P + d.c - 1) + 6 * d.j P + 2 * d.c := by
  have ht := h.move.bound hp (fun D hd => h.prior _ (mem_native.mp hd).2
    (hp.piece _ (mem_native.mp hd).1)) h.admiss h.pts
  have hs := h.rewards hp
  have hb := bill_lower d.Q (d.M \ total P)
  rw [h.refund] at hb
  change 6 * pot d.Q d.M + 6 * (bill d.Q (d.M \ total P) : ℤ) + 12 * (d.r P : ℤ) ≤
      (∑ D ∈ d.R P, d.wage D) + 3 * (((d.j P + d.Δ.card) - 1 : ℕ) : ℤ) +
      6 * (d.j P : ℤ) + 2 * (pos d.G (verts (total P))).card at ht
  have := h.ghost (verts (total P))
  have := h.lin
  have := h.count
  have := h.high
  omega

lemma muster :
    d.b P = 0 ∧ d.r P = 0 ∧ d.j P + d.c ≤ 1 ∧
    (1 + 2 * d.a P + d.j P + d.c ≤ (d.R P).card) := by
  have := h.ledger hp
  have := h.isolates hp
  have := h.count_R hp
  have := h.lin
  omega

lemma only : d.R P = P := by
  refine Finset.Subset.antisymm (foreign_filter ..) ?_
  intro D hd
  refine mem_foreign.mpr ⟨hd,?_⟩
  intro hs
  have hh : D ∈ d.N P := mem_native.mpr ⟨hd,hs⟩
  have ht := h.move.slots hp.toPacking
  change assignments d.E (d.N P) ≤ d.j P + d.Δ.card - 1 at ht
  have hc : 1 ≤ assignments d.E (d.N P) :=
    (seats_spec (hp.piece _ hd) d.E).1.trans (Finset.single_le_sum
      (f:=seats d.E) (fun _ _ => Nat.zero_le _) hh)
  have := (h.muster hp).2.2.1
  have := h.count
  omega
end Vault.Sound
end Liu757

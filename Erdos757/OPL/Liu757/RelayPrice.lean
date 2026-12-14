module

public import OPL.Liu757.RelayMint

@[expose] public section

/-!
# Pay jointly for the three ordinary arm pieces and any discarded mark
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma Packing.used (hp : Packing P) (hd : D ∈ P) (he : e ∈ total P)
    (hx : i ∈ verts D) (hy : i ∈ e) : e ∈ D := by
  obtain ⟨F,hF,hf⟩ := mem_total.mp he
  by_cases hn : D = F
  · exact hn.symm ▸ hf
  exact False.elim (Finset.disjoint_left.mp (hp.disj hd hF hn) hx (subset_verts hf hy))

lemma mark_loss (hi : e ∈ E) (ha : e.card = 3) (ho : e ∉ O) :
    2 * E.card + 1 ≤ bill O E := by
  have hb := Finset.add_sum_erase E (fee O) hi
  rw [fee_mark ha ho] at hb
  have hh := bill_lower O (E.erase e)
  have := Finset.card_erase_add_one hi
  unfold bill at *
  omega

namespace Relay
variable (h : Relay O E Q Z C x u v y z T e f g)
local notation "A₁" => anchor x u f
local notation "A₂" => anchor x v g
local notation "K₀" => carryOn E C f g
local notation "W₀" => carried E C x u v f g
local notation "J₀" => (oldLabel O K₀)
local notation "φ₀" => shiftArms x u v f g
include h

lemma bargain (hp : Reduces W₀ P) :
    18 + 6 * ((W₀ \ total P).card : ℤ) ≤
      6 * ((foreign E (verts C) P).card : ℤ) + 3 * (((W₀ \ total P).card - 1 : ℕ) : ℤ) := by
  let R := foreign E (verts C) P
  have hc := h.voyage.bound hp (fun D hd => h.previous (mem_native.mp hd).2
    (hp.piece _ (mem_native.mp hd).1)) h.ready (by simp [verts])
  have hn : (pos (∅ : Family α) (verts (total P))).card = 0 := by simp [pos_left]
  rw [Finset.sdiff_empty,Finset.card_empty,Nat.add_zero,hn] at hc
  have hg := h.gain
  have hr : R ⊆ P := foreign_filter E (verts C) P
  by_cases hm : A₁ ∈ total P ∧ A₂ ∈ total P
  · have hl : ∀ D ∈ R, debit J₀ W₀ ∅ C D ≤ 6 := by
      intro D hd
      have hh := hr hd
      have hs := (sub_total hh).trans hp.sub
      have hD := hp.piece _ hh
      by_cases hx : x ∈ verts D
      · exact h.powered hs hD (hp.toPacking.used hh hm.1 hx (Finset.mem_insert_self ..))
          (hp.toPacking.used hh hm.2 hx (Finset.mem_insert_self ..))
      exact h.unmerged hs hD (mem_foreign.mp hd).2 hx
    have ht := Finset.sum_le_sum hl
    rw [Finset.sum_const,nsmul_eq_mul] at ht
    have := bill_lower J₀ (W₀ \ total P)
    unfold R at ht
    omega
  have hpen : 2 * (W₀ \ total P).card + 1 ≤ bill J₀ (W₀ \ total P) := by
    by_cases h1 : A₁ ∈ total P
    · exact mark_loss (Finset.mem_sdiff.mpr ⟨h.stop,fun h2 => hm ⟨h1,h2⟩⟩) h.new2.1 h.no2
    exact mark_loss (Finset.mem_sdiff.mpr ⟨h.start,h1⟩) h.new1.1 h.no1
  have ht := hp.toPacking.one_extra hr x (debit J₀ W₀ ∅ C) 6 (by decide)
    (fun D hd => h.charged ((sub_total (hr hd)).trans hp.sub) (hp.piece D (hr hd)))
    (fun D hd => h.unmerged ((sub_total (hr hd)).trans hp.sub) (hp.piece D (hr hd))
      (mem_foreign.mp hd).2)
  unfold R at ht
  omega

lemma cap (hp : Reduces W₀ P) :
    (W₀ \ total P).card ≤ 1 ∧ 3 ≤ (foreign E (verts C) P).card := by
  let R := foreign E (verts C) P
  let H := insert x T
  have hv : ∀ D ∈ R, (verts D ∩ H).Nonempty := by
    intro D hd
    obtain ⟨hh,hn⟩ := mem_foreign.mp hd
    by_cases hx : x ∈ verts D
    · exact ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_insert_self ..⟩⟩
    obtain ⟨i,hi,I,_,_,_,he⟩ := h.odd ((sub_total hh).trans hp.sub) hn hx
    exact ⟨i,Finset.mem_inter.mpr ⟨subset_verts he.edge he.tip,Finset.mem_insert_of_mem hi⟩⟩
  have ht' := Finset.sum_le_sum (s:=R) fun D hd =>
    Nat.succ_le_iff.mpr (Finset.card_pos.mpr (hv D hd))
  have hh : (R : Set (Family α)).PairwiseDisjoint (fun D => verts D ∩ H) := by
    intro D hd F hf hn
    exact (hp.disj (mem_foreign.mp hd).1 (mem_foreign.mp hf).1 hn).mono
      Finset.inter_subset_left Finset.inter_subset_left
  rw [Finset.sum_const,smul_eq_mul,show Nat.succ 0 = 1 from rfl,mul_one,←Finset.card_biUnion hh] at ht'
  have hs : R.card ≤ H.card := ht'.trans (Finset.card_le_card
    (Finset.biUnion_subset.mpr fun D _ => Finset.inter_subset_right))
  have he : H.card ≤ 4 := (Finset.card_insert_le ..).trans_eq (by rw [h.width])
  have := h.bargain hp
  unfold R at hs
  omega

end Relay
end Liu757

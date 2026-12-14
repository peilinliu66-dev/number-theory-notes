module

public import OPL.Liu757.RelayPrice
public import OPL.Liu757.BridgeCut

@[expose] public section

/-!
# A surviving piece with a single rim attachment
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Relay
variable (h : Relay O E Q Z C x u v y z T e f g)
local notation "A₁" => anchor x u f
local notation "A₂" => anchor x v g
local notation "K₀" => carryOn E C f g
local notation "W₀" => carried E C x u v f g
local notation "J₀" => (oldLabel O K₀)
local notation "φ₀" => shiftArms x u v f g
include h

omit h in
lemma old_piece (hs : D ⊆ W₀) (hx : x ∉ verts D) : D ⊆ K₀ := by
  intro I hi
  have hu := hs hi
  simp only [carried,Finset.mem_insert] at hu
  rcases hu with h1|h1|hu
  · exact False.elim (hx (subset_verts hi (by rw [h1];exact Finset.mem_insert_self ..)))
  · exact False.elim (hx (subset_verts hi (by rw [h1];exact Finset.mem_insert_self ..)))
  exact hu

lemma solo (hp : Reduces W₀ P) :
    ∃ D ∈ P, x ∉ verts D ∧ ∃ i ∈ endsC C, ∃ I ∈ K₀, Pendant D I i ∧
      D.erase I ⊆ del E (verts C) := by
  let R := foreign E (verts C) P
  let H := R.filter (fun D => x ∉ verts D)
  have hr : H ⊆ R := Finset.filter_subset _ _
  have hm : (R \ H).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro D hd F hf
    have hun (B) (hb : B ∈ R \ H) : B ∈ P ∧ x ∈ verts B := by
      obtain ⟨hr',hn⟩ := Finset.mem_sdiff.mp hb
      exact ⟨(mem_foreign.mp hr').1,Classical.byContradiction fun hx => hn (Finset.mem_filter.mpr ⟨hr',hx⟩)⟩
    obtain ⟨h1,h2⟩ := hun _ hd
    obtain ⟨h3,h4⟩ := hun _ hf
    exact Classical.byContradiction fun hne => Finset.disjoint_left.mp (hp.disj h1 h3 hne) h2 h4
  have h2 : 2 ≤ H.card := by
    have hk : 3 ≤ R.card := (h.cap hp).2
    have := Finset.card_sdiff_add_card_eq_card hr
    omega
  have ht : ∃ D ∈ H, (verts D ∩ T).card ≤ 1 := by
    by_contra! hn
    have ht' := Finset.sum_le_sum (s:=H) fun D hd => Nat.succ_le_iff.mpr (hn D hd)
    have hu : (H : Set (Family α)).PairwiseDisjoint (fun D => verts D ∩ T) := by
      intro D hd F hf hh
      exact (hp.disj (mem_foreign.mp (hr hd)).1 (mem_foreign.mp (hr hf)).1 hh).mono
        Finset.inter_subset_left Finset.inter_subset_left
    rw [Finset.sum_const,smul_eq_mul,←Finset.card_biUnion hu] at ht'
    have hh : H.card * 2 ≤ T.card := ht'.trans (Finset.card_le_card
      (Finset.biUnion_subset.mpr fun D _ => Finset.inter_subset_right))
    rw [h.width] at hh
    omega
  obtain ⟨D,hd,hl⟩ := ht
  obtain ⟨hD,hn⟩ := mem_foreign.mp (hr hd)
  have hs := (sub_total hD).trans hp.sub
  have hx := (Finset.mem_filter.mp hd).2
  obtain ⟨i,hi,I,hI,hc,hr',he⟩ := h.odd hs hn hx
  refine ⟨D,hD,hx,i,hr',I,hI,he,?_⟩
  intro W hw
  obtain ⟨hne,hw⟩ := Finset.mem_erase.mp hw
  have hk := old_piece hs hx hw
  refine mem_del.mpr ⟨(Finset.mem_sdiff.mp (keep hk)).1,Finset.disjoint_left.mpr ?_⟩
  intro j hj ht
  have hxy := subset_verts hw hj
  obtain ⟨ha,hb,hd⟩ := h.remaining hk hj ht
  have hT := h.rem j ha (fun hh => hx (hh ▸ hxy)) hb hd
  have hij := Finset.card_le_one.mp hl j (Finset.mem_inter.mpr ⟨hxy,hT⟩) i
    (Finset.mem_inter.mpr ⟨subset_verts he.edge he.tip,hi⟩)
  exact hne (he.only hw (hij ▸ hj))
end Relay
end Liu757

module

public import OPL.Liu757.Guarded

@[expose] public section

/-!
# Degree propagation in the circuit-only branch
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma l3_fan_bound (hl : IsL3 C) (hv : v ∈ verts C) :
    2 * deg C v + 1 ≤ (verts C).card := by
  have hs : (fan C v).biUnion (fun e => e.erase v) ⊆ (verts C).erase v := by
    intro x hx
    obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr ⟨hne,subset_verts (mem_fan.mp he).1 hx⟩
  have hd : Set.PairwiseDisjoint ((fan C v) : Set (Finset α)) (fun e : Finset α => e.erase v) := by
    intro e he f hf hne
    apply Finset.disjoint_left.mpr
    intro x hxe hxf
    obtain ⟨he,hv⟩ := mem_fan.mp he
    obtain ⟨hf,hv'⟩ := mem_fan.mp hf
    obtain ⟨hn,hxe⟩ := Finset.mem_erase.mp hxe
    exact hne (linear_eq hl he hf hxe (Finset.mem_erase.mp hxf).2 hv hv' hn)
  have he : ∀ e ∈ fan C v, (e.erase v).card = 2 := by
    intro e he
    obtain ⟨he,hv⟩ := mem_fan.mp he
    have := Finset.card_erase_add_one hv
    rw [hl.card3 _ he] at this
    omega
  have hc := Finset.card_le_card hs
  rw [Finset.card_biUnion hd,Finset.sum_const_nat he,fan,inc_singleton] at hc
  have := Finset.card_erase_add_one hv
  omega

lemma l3_weight (hl : IsL3 C) : ∑ x ∈ verts C, deg C x = C.card * 3 := by
  rw [←pos_right,pos_left]
  apply Finset.sum_const_nat
  intro e he
  rw [Finset.inter_eq_left.mpr (subset_verts he),hl.card3 _ he]

lemma GapCircuit.connected (hc : GapCircuit H C) : Joined C := by
  intro A hs hn hn' hd
  have h1 : A ⊂ C := ⟨hs,fun hh => by
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hh] at hn';simp at hn'⟩
  have h2 : C \ A ⊂ C := by
    refine ⟨Finset.sdiff_subset,fun hk => ?_⟩
    obtain ⟨e,he⟩ := hn
    exact (Finset.mem_sdiff.mp (hk (hs he))).2 he
  have hh := Finset.card_union_of_disjoint hd
  rw [←verts_union,Finset.union_sdiff_of_subset hs] at hh
  have := hc.proper _ h1 hn
  have := hc.proper _ h2 hn'
  have := Finset.card_sdiff_add_card_eq_card hs
  have := hc.low
  omega

structure Ribbon (O E Q : Family α) (Z : Finset α) (C : Family α) : Prop extends Glow O E Q Z where
  fclear : F7Free (E ∩ O)
  qclear : Q8Free (E ∩ O)
  circ : GapCircuit (E ∩ O) C

lemma Glow.ribbon (h : Glow O E Q Z) (hf : F7Free (E ∩ O)) (hq : Q8Free (E ∩ O)) :
    ∃ C, Ribbon O E Q Z C := by
  rcases h.obstruction with ⟨φ,hi,hh⟩|⟨φ,hi,hh⟩|⟨C,hc⟩
  · exact False.elim (f7_iff.mp hf _ hi hh)
  · exact False.elim (q8_iff.mp hq _ hi hh)
  exact ⟨C,h,hf,hq,hc⟩

end Liu757

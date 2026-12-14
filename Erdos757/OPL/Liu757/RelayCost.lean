module

public import OPL.Liu757.RelayStage

@[expose] public section

/-!
# Cost, measure and available room after the alternating identification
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

lemma topup : τ E ≤ τ W₀ + 2 := by
  obtain ⟨W,hw⟩ := h.ready.clean.opt
  let A : Finset α := if x ∈ W then {u,v} else {y,z}
  have ha : A.card ≤ 2 := by
    unfold A;split
    · simp [h.uv]
    simp [h.yz]
  have hh : IsTransversal C (W ∪ A) := by
    by_cases hx : x ∈ W
    · apply enlarge h.cover
      exact Finset.insert_subset (Finset.mem_union_left _ hx)
        (show ({u,v} : Finset α) ⊆ W ∪ A by simp only [A,ite_eq_left hx];exact Finset.subset_union_right)
    apply enlarge h.other
    simp [A,hx]
  have dress (I : Finset α) (j : α) (hj : j ∈ I) (hr : j = u ∨ j = v)
      (hi : anchor x j I ∈ W₀) : (I ∩ (W ∪ A)).Nonempty := by
    obtain ⟨w,hme⟩ := hw.1 _ hi
    obtain ⟨hv,ht⟩ := Finset.mem_inter.mp hme
    rcases Finset.mem_insert.mp hv with he|he
    · have hx : x ∈ W := he ▸ ht
      exact ⟨j,Finset.mem_inter.mpr ⟨hj,Finset.mem_union_right _ (by simpa [A,hx] using hr)⟩⟩
    exact ⟨w,Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase he,Finset.mem_union_left _ ht⟩⟩
  have hcov : IsTransversal E (W ∪ A) := by
    intro I hi
    by_cases hc : I ∈ C
    · exact hh I hc
    by_cases hf : I = f
    · subst I;exact dress _ _ h.atU.tip (.inl rfl) h.start
    by_cases hg : I = g
    · subst I;exact dress _ _ h.atV.tip (.inr rfl) h.stop
    have hk : I ∈ K₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hi,hc⟩,by simp [hf,hg]⟩
    exact enlarge hw.1 Finset.subset_union_left I (retained hk)
  exact (tau_le hcov).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hw.2.le ha))

lemma split : ({f,g} : Family α) ⊆ E \ C :=
  Finset.insert_subset h.atU.edge (Finset.singleton_subset_iff.mpr h.atV.edge)

lemma smaller : (W₀).card + 6 = E.card ∧ measure W₀ + 10 ≤ measure E := by
  have ho : A₁ ∉ insert A₂ K₀ := by simp [h.unique,h.first]
  have hr : (W₀).card = (K₀).card + 2 := by
    rw [carried,Finset.card_insert_of_notMem ho,Finset.card_insert_of_notMem h.second]
  have ht := Finset.card_sdiff_add_card_eq_card h.split
  have hb := Finset.card_sdiff_add_card_eq_card h.base.inside
  rw [h.six] at hb
  simp only [Finset.card_insert_of_notMem (show f ∉ ({g} : Family α) by simp [h.fg]),
    Finset.card_singleton] at ht
  change (K₀).card + (1+1) = _ at ht
  have := h.fewer
  unfold measure
  omega

lemma total_fee : bill J₀ W₀ + 10 = bill O E := by
  have ho : A₁ ∉ insert A₂ K₀ := by simp [h.unique,h.first]
  have hp : bill J₀ W₀ = 3 + (3 + bill J₀ K₀) := by
    unfold bill
    rw [carried,Finset.sum_insert ho,Finset.sum_insert h.second,fee_mark h.new1.1 h.no1,
      fee_mark h.new2.1 h.no2]
  have hK : bill J₀ K₀ = bill O K₀ := by
    refine Finset.sum_congr rfl fun I hi => ?_
    simp [fee,oldLabel,hi]
  have ord (I) (hi : I ∈ E ∩ O) : fee O I = 2 := by
    simp [fee,h.lin.card3 _ hi,(Finset.mem_inter.mp hi).2]
  have hC : bill O C = 12 := by
    rw [bill,Finset.sum_const_nat (m:=2) (fun I hi => ord _ (h.base.sub hi)),h.six]
  have hfg : bill O {f,g} = 4 := by
    simp [bill,h.fg,ord _ h.ordU,ord _ h.ordV]
  have hq := bill_diff O h.split
  change bill O K₀ + _ = _ at hq
  have := bill_diff O h.base.inside
  omega

lemma gain : 3 ≤ pot J₀ W₀ := by
  have := h.high
  have := h.topup
  have := h.fewer
  have := h.total_fee
  unfold pot potOn at *
  omega

lemma stable (hs : D ⊆ W₀) (hd : Piece D) : Good J₀ D := by
  have hu := Finset.card_le_card hs
  have hv := Finset.card_le_card (verts_mono hs)
  have hh := h.smaller.2
  exact h.ih _ _ (by unfold measure at *;omega) (h.ready.mono hs) hd

lemma previous (hs : D ⊆ del E (verts C)) (hd : Piece D) : Good O D := by
  have ht : D ⊆ del E {y} := fun _ hi => h.parent (h.cold (hs hi))
  exact h.ih _ _ (measure_lt (Finset.ssubset_of_subset_of_ssubset hs h.voyage.cut))
    ((h.guarded y h.yC).mono ht) hd

end Relay
end Liu757

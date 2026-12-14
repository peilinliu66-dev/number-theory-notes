module

public import OPL.Liu757.OneSeat

@[expose] public section

/-!
# Six ports on six different rows at saturation
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


namespace Panel

variable (h : Panel O E P)
include h


lemma one_spreads (hs : Saturated E P) (hb : B ∈ P) (h1 : seats E B = 1)
    (hk : 2 ≤ pot O B) (hp : (ports E B).card ≤ 6) :
    6 ≤ (rejected E P).card := by
  obtain ⟨he,hall,hsix,hd⟩ := h.all_defective hs hb h1 hk hp
  have hcov : ∀ p ∈ ports E B, ∃ I ∈ layout O B, p.2 ∈ I := by
    intro p hpp
    rw [←hall] at hpp
    exact mem_verts.mp (mem_pos.mp hpp).2.1
  refine hsix.trans (Finset.card_le_card_of_injOn Prod.fst
    (fun p hp => h.port_row hb hp) ?_)
  intro p hp' r hr heq
  by_contra hne
  obtain ⟨q,hq,hpq,hban⟩ := h.antagonist hs hb h1 hp'
  obtain ⟨I,hi,hqi⟩ := hcov _ hq
  have hsame : ∀ w ∈ ports E B, w.1 = p.1 → w ∈ pos (E \ B) I := by
    intro w hw hw'
    obtain ⟨J,hj,hwj⟩ := hcov _ hw
    by_cases hji : J = I
    · exact mem_pos_of_port hw (hji ▸ hwj)
    exact False.elim (hban _ hw hw' (((h.good B hb).two he).defective _ _
      (hd _ hj).1 (hd _ hi).1 ((chosen O B).1.disj hj hi hji) _ hwj _ hqi))
  have hh : ({p,r,q} : Finset (Port α)) ⊆ pos (E \ B) I :=
    Finset.insert_subset (hsame p hp' rfl)
      (Finset.insert_subset (hsame r hr heq.symm) (Finset.singleton_subset_iff.mpr
        (mem_pos_of_port hq hqi)))
  have hk' := Finset.card_le_card hh
  rw [Finset.card_eq_three.mpr ⟨p,r,q,hne,fun h' => hpq (congrArg Prod.fst h'),
    fun h' => hpq (heq.trans (congrArg Prod.fst h')),rfl⟩,(hd _ hi).2] at hk'
  omega

lemma seven (hs : Saturated E P) (hn : (rejected E P).card ≤ 5)
    (hb : B ∈ P) (h1 : seats E B = 1) (hk : 2 ≤ pot O B) :
    7 ≤ (ports E B).card := by
  by_contra! he
  have := h.one_spreads hs hb h1 hk (by omega)
  omega

lemma big_block (hb : B ∈ P) (hv : 3 ≤ pot O B) (hp : (ports E B).card ≤ 7) :
    pot O B = 3 ∧ excess O B = 2 ∧ (layout O B).card = 2 ∧
      6 ≤ (compressed E O B).card ∧ seats E B = 2 := by
  obtain ⟨hl,hc⟩ := h.block_price hb
  have hh := (h.good B hb).bound.resolve_right (fun hh => by have := hh.1; omega)
  have hx : excess O B = 2 := by unfold excess at *;omega
  have hn : 0 < L O B := by unfold excess at *;omega
  have ht := (h.good B hb).tight hx hn
  have hu : L O B = (layout O B).card * 2 := by
    unfold L score
    exact Finset.sum_const_nat fun J hj => (ht.intact J (chosen_scored hj)).2
  exact ⟨by unfold excess at *;omega,hx,by unfold excess at *;omega,
    by unfold excess at *;omega,
    seats_two (Sharp.minor_ports (h.good B hb) hx hn (by unfold excess at *;omega))⟩

end Panel

end Liu757

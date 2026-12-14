module

public import OPL.Liu757.Point

@[expose] public section

/-!
# Maximum degree and exactness for a cubic point at high potential
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



lemma bill_extra (h : ¬ F ⊆ O) : 2 * F.card + 1 ≤ bill O F := by
  obtain ⟨e,he,hn⟩ := Finset.not_subset.mp h
  have hs : 3 ≤ fee O e := by unfold fee;split_ifs <;> decide
  have hh := Finset.sum_erase_add _ (fee O) he
  have hk := Finset.card_erase_add_one he
  have hv := bill_lower O (F.erase e)
  unfold bill at *
  omega

namespace Point

variable (h : Point O E P x)
include h


lemma degrees :
    deg E x ≤ 4 ∧
    (3 ≤ pot O E → deg E x ≤ 3 ∧
      (deg E x = 3 → (rejected E P).card = 3 ∧ (rejected E P) ⊆ O ∧
        (verts E \ verts (total P)).card = 1)) := by
  have hn := h.lower
  have hu := h.upper
  have hp := h.price'
  have hd := h.demand
  have hi := h.prior
  have hc := h.cost
  have hs := h.strict h.positive
  have hk := h.total_price
  have hl := loss_zero h.tiny O
  have hb := bill_lower O (rejected E P)
  have hk₄ : (rejected E P).card = 4 → deg E x ≥ 3 → pot O (total P) ≤ 3 := by
    intro ha hd
    exact h.no_four ha (by omega) h.tiny (fun he _ hg => h.at_full (by omega) hg)
  have hk₅ : (rejected E P).card = 5 → deg E x = 5 → pot O (total P) ≤ 4 := by
    intro ha he
    have ht := h.no_slack (show Saturated E P by unfold Saturated;omega)
      (.inr ⟨ha,by omega,h.pair_max (by omega)⟩) h.tiny
    omega
  have hk' : (rejected E P).card ≤ 5 → (rejected E P).card = assignments E P + 1 →
      6 * pot O (total P) = 2 * ((ports E (total P)).card : ℤ) + 3 * assignments E P →
      pot O (total P) ≤ (assignments E P : ℤ) := fun hN hs he => h.no_tight hs hN h.tiny he
  refine ⟨by omega,fun hhigh => ⟨by omega,fun h3 => ?_⟩⟩
  have hN : (rejected E P).card = 3 := by omega
  refine ⟨hN,?_,by omega⟩
  by_contra hh
  have := bill_extra hh
  omega

lemma full (hh : 3 ≤ pot O E) (hv : deg E x = 3) :
    total P = del E {x} ∧ Inc E {x} ⊆ O ∧ verts (total P) = verts E \ {x} ∧
      pot O E - 1 ≤ pot O (total P) := by
  obtain ⟨hn,hO,hl⟩ := (h.degrees.2 hh).2 hv
  have hb := h.min_reject (hn.trans hv.symm)
  have hcard := Finset.card_sdiff_add_card_eq_card h.inside.sub
  change (E \ total P).card = 3 at hn
  have hk := inc_card_add_del E {x}
  rw [inc_singleton] at hk
  refine ⟨Finset.eq_of_subset_of_card_le h.red.sub (by omega),hb.symm ▸ hO,?_,?_⟩
  · have hm := Finset.card_sdiff_add_card_eq_card (verts_mono h.inside.sub)
    have hr := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr h.here)
    rw [Finset.card_singleton] at hr
    exact Finset.eq_of_subset_of_card_le
      (Finset.subset_sdiff.mpr ⟨verts_mono h.inside.sub,h.dis⟩) (by omega)
  · have hd := h.demand
    have hm := bill_lower O (rejected E P)
    unfold rejected at hd hm
    omega

end Point

lemma Failure.degrees (h : Failure O E) (hx : x ∈ verts E) :
    deg E x ≤ 4 ∧ (3 ≤ pot O E → deg E x ≤ 3) := by
  obtain ⟨P,hr⟩ := (h.piece.clean.mono (del_subset E {x})).reduce
  have hh := (h.point hx hr).degrees
  exact ⟨hh.1,fun hp => (hh.2 hp).1⟩

end Liu757

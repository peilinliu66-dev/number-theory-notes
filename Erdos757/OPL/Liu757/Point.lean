module

public import OPL.Liu757.FourPress

@[expose] public section

/-!
# Deleting one point: the exact local accounts
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



structure Point (O E : Family α) (P : Collection α) (x : α) : Prop extends Panel O E P where
  here : x ∈ verts E
  small : ∀ e ∈ E, e.card ≤ 3
  cost : 2 ≤ pot O E
  red : Reduces (del E {x}) P

lemma Failure.point (h : Failure O E) (hx : x ∈ verts E) (hr : Reduces (del E {x}) P) :
    Point O E P x := by
  have hi := reduces_inside hr
    (pin_delete (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty _))
  exact ⟨⟨h.sharp,hr.toPacking,hi,fun B hb => h.toChallenge.sub (hi _ hb) (hr.piece _ hb)⟩,
    hx,h.admiss.size,h.cost,hr⟩

namespace Point

variable (h : Point O E P x)
include h


lemma dis : Disjoint (verts (total P)) {x} :=
  (verts_del_disjoint E {x}).mono_left (verts_mono h.red.sub)

lemma prior : 1 ≤ (verts E \ verts (total P)).card :=
  Finset.card_pos.mpr ⟨x,Finset.mem_sdiff.mpr ⟨h.here,Finset.disjoint_right.mp h.dis (by simp)⟩⟩

lemma incident : Inc E {x} ⊆ rejected E P :=
  (removed_ledger (Finset.singleton_subset_iff.mpr h.here) h.red).2.1

lemma lower : deg E x ≤ (rejected E P).card :=
  (inc_singleton E x) ▸ Finset.card_le_card h.incident

lemma positive : (rejected E P).Nonempty := Finset.card_pos.mp ((deg_pos h.here).trans_le h.lower)

lemma tiny : ∀ e ∈ rejected E P, e.card ≤ 3 :=
  fun _ he => h.small _ (Finset.mem_sdiff.mp he).1

lemma save : τ E ≤ τ (total P) + 1 := by
  rw [h.red.same]
  simpa using tau_del_le h.sharp.piece.clean {x}

lemma price' : 6 * pot O E + 3 * ((rejected E P).card : ℤ) + loss O (rejected E P) +
       12 * (verts E \ verts (total P)).card + 2 * deg E x + 3 ≤ 54 := by
  have hp := h.sharp.price h.pack h.inside h.good h.positive h.dis.symm
  rw [pos_singleton] at hp
  have := h.save
  unfold rejected
  omega

lemma demand : pot O E + bill O (rejected E P) + 2 * ((verts E \ verts (total P)).card : ℤ) ≤
    pot O (total P) + 9 := by
  have := pot_sub O h.inside.sub
  have := h.save
  unfold rejected
  omega

lemma poss : (pos (rejected E P) (verts (total P) ∪ {x})).card =
    (ports E (total P)).card + deg E x := by
  have h' := pos_diff h.inside.sub {x}
  rw [pos_zero h.dis,pos_singleton E] at h'
  rw [pos_add _ h.dis]
  simp only [rejected,ports,add_zero] at *
  rw [h']

lemma upper : (ports E (total P)).card + deg E x ≤ 3 * (rejected E P).card := by
  rw [←h.poss]
  exact pos_bound (fun _ hg => (Finset.card_le_card Finset.inter_subset_left).trans (h.tiny _ hg))

lemma at_full (hh : (ports E (total P)).card + deg E x = 3 * (rejected E P).card)
    (he : e ∈ rejected E P) : ¬ Disjoint e (verts (total P)) := by
  have hf := full_pos h.tiny (h.poss.trans hh) he
  intro hd
  have hs : e ∩ (verts (total P) ∪ {x}) ⊆ {x} :=
    fun _ hv => (Finset.mem_union.mp (Finset.mem_inter.mp hv).2).resolve_left
      (Finset.disjoint_left.mp hd (Finset.mem_inter.mp hv).1)
  have hh' := Finset.card_le_card hs
  rw [hf,Finset.card_singleton] at hh'
  omega

lemma min_reject (hh : (rejected E P).card = deg E x) : Inc E {x} = rejected E P :=
  Finset.eq_of_subset_of_card_le h.incident (by rw [hh,inc_singleton])

lemma pair_max (hh : (rejected E P).card = deg E x) :
    ∀ g ∈ rejected E P, (g ∩ verts (total P)).card ≤ 2 := by
  intro g hg
  have hx : x ∈ g := by
    have hh' := (mem_inc.mp ((h.min_reject hh).symm ▸ hg : g ∈ Inc E {x})).2
    simpa using hh'
  have hm := (Finset.card_le_card (Finset.insert_subset hx
    (show g ∩ verts (total P) ⊆ g from Finset.inter_subset_left))).trans (h.tiny _ hg)
  rw [Finset.card_insert_of_notMem (fun he => Finset.disjoint_right.mp h.dis
    (Finset.mem_singleton_self x) (Finset.mem_inter.mp he).2)] at hm
  omega

end Point
end Liu757

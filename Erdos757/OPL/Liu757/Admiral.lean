module

public import OPL.Liu757.TwinSharp

@[expose] public section

/-!
# The exact degree-four slack account
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


structure Admiral (O E : Family α) (P : Collection α) (x : α) : Prop extends Point O E P x where
  four : deg E x = 4

noncomputable def drag (O E D : Family α) : ℤ :=
  2 * ((ports E D).card : ℤ) + 3 * seats E D - 6 * pot O D

lemma Panel.drag_le (h : Panel O E P) (hd : D ∈ P) :
    drag O E D ≤ 2 * ((ports E (total P)).card : ℤ) + 3 * assignments E P - 6 * pot O (total P) := by
  have hh := Finset.single_le_sum (s:=P) (f:=drag O E)
    (fun _ hb => sub_nonneg.mpr (h.price hb)) hd
  unfold drag at *
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,
    ←h.pack.pot, ←Nat.cast_sum, ←Nat.cast_sum, h.pack.total_ports] at hh
  exact hh

namespace Admiral
variable (h : Admiral O E P x)
include h

lemma limits : 4 ≤ (rejected E P).card ∧ (rejected E P).card ≤ 6 ∧
    (verts E \ verts (total P)).card = 1 ∧
    (4 < (rejected E P).card → rejected E P ⊆ O) ∧ loss O (rejected E P) ≤ 7 := by
  have := h.lower
  have := h.four
  have := h.price'
  have := h.prior
  have := h.cost
  have := loss_zero h.tiny O
  exact ⟨by omega,by omega,by omega,fun h₁ => loss_ordinary h.tiny (by omega),by omega⟩

lemma alive (hy : y ∈ verts E) (hn : y ≠ x) : y ∈ verts (total P) := by
  by_contra hn'
  have hs : ({x,y} : Finset α) ⊆ verts E \ verts (total P) := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff, Finset.mem_sdiff]
    exact ⟨⟨h.here,Finset.disjoint_right.mp h.dis (by simp)⟩,hy,hn'⟩
  have := Finset.card_le_card hs
  simp [Ne.symm hn,h.limits.2.2.1] at this

lemma notPair (he : e ∈ rejected E P) : e.card ≠ 2 := by
  intro hh
  have hi := loss_min h.tiny he O
  have := h.limits.2.2.2.2
  simp [penalty,fee,hh] at hi
  omega

lemma keep (he : e ∈ E) (ho : e ∉ O) (hx : x ∉ e) : e ∈ total P := by
  by_contra hn
  have hr : e ∈ rejected E P := Finset.mem_sdiff.mpr ⟨he,hn⟩
  by_cases hk : 4 < (rejected E P).card
  · exact ho (h.limits.2.2.2.1 hk hr)
  have := h.four
  have := h.limits.1
  rw [←h.min_reject (by omega)] at hr
  exact hx (by simpa using (mem_inc.mp hr).2)

lemma floor : 2 * ((rejected E P).card : ℤ) - 5 ≤ pot O (total P) := by
  have := h.demand
  have := h.cost
  have := h.prior
  have := bill_lower O (rejected E P)
  omega

lemma slack (hd : D ∈ P) :
    drag O E D + 3 * (((rejected E P).card : ℤ) - assignments E P - 1) ≤
      19 - 3 * (rejected E P).card := by
  have := h.drag_le hd
  have := h.four
  have := h.floor
  have := h.upper
  omega

lemma clean (hd : D ∈ P) (hh : 2 ≤ drag O E D) : rejected E P ⊆ O := by
  by_contra hn
  have := h.drag_le hd
  have := h.four
  have := h.lower
  have := h.upper
  have := h.demand
  have := h.cost
  have := h.prior
  have := h.strict h.positive
  have := bill_extra hn
  omega

end Admiral
end Liu757

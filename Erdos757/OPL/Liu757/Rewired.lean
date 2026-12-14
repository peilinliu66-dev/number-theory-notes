module

public import OPL.Liu757.WideRead

@[expose] public section

/-!
# A replacement bound with no admissibility assumption on the original full system
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



/-- A switch which preserves all original rows outside U and adds only
    essential rows in a single exceptional piece. k is the total number of
    unrefunded exterior incidences, verified on every subset of the exterior. -/
structure Rewired (O E Q M : Family α) (U : Finset α) (P : Collection α) (k : ℕ) : Prop where
  piece : Piece E
  zero : L O E = 0
  amend : Amend O E Q M U
  prop : del E U ⊂ E
  reduce : Reduces M P
  good : ∀ B ∈ P, Good Q B
  stays : M = del E U ∪ newRows E U P
  one : (foreign E U P).card ≤ 1
  outside : ∀ V : Finset α, Disjoint V U → (pos E V).card ≤ (pos M V).card + k

namespace Rewired

variable (h : Rewired O E Q M U P k)
include h


lemma off_bound : (off E U P).card ≤ k := by
  let V := verts (total (native E U P))
  have hp := h.outside V (native_disj ..)
  have he := pos_diff (del_subset E U) V
  rw [inc_del] at he
  have hx := pos_add_edges V (show Disjoint (del E U) (newRows E U P) from
    Finset.sdiff_disjoint.symm)
  have hz := pos_zero (show Disjoint (verts (newRows E U P)) V from
    (h.reduce.toPacking.new_disj E U).symm)
  rw [←h.stays,hz] at hx
  unfold off
  exact (inc_le_pos _ V).trans (by omega)

lemma mainstream (hn : (native E U P).Nonempty) :
    (∑ B ∈ native E U P, residual E Q U B) + (native E U P).card + 1 ≤
      (k : ℤ) + (M \ total P).card := by
  have hp := h.reduce.toPacking.mono (native_filter E U P)
  have hc := hp.norm_charge (native_inside h.prop P) h.piece
    (fun B hb => h.good B (mem_native.mp hb).1) hn
  have hl := h.reduce.toPacking.off_links E U
  have hm : missingRows E U P ⊆ M \ total P := Finset.sdiff_subset_sdiff
    (show del E U ⊆ M from h.stays.symm ▸ Finset.subset_union_left) (Finset.Subset.refl _)
  have hu := Finset.card_le_card hm
  have hd := h.off_bound
  rw [hp.residual_native (native_sub ..)]
  omega

lemma elsewhere :
    ∑ B ∈ foreign E U P, residual E Q U B ≤ 4 * ((foreign E U P).card : ℤ) := by
  have hh := Finset.sum_le_sum (s:=foreign E U P) (f:=fun B => residual E Q U B)
    (g:=fun _ => (4 : ℤ)) (fun B hb => by
      have hb' := (mem_foreign.mp hb).1
      have he := (h.good _ hb').norm (h.amend.transfer ((sub_total hb').trans h.reduce.sub))
      unfold residual
      omega)
  simpa [mul_comm] using hh

lemma charge :
    2 * pot Q M + (M \ total P).card +
      4 * ((verts M \ verts (total P)).card : ℤ) ≤
      (∑ B ∈ P, residual E Q U B) + k := by
  have hh := h.amend.score h.reduce (Layout.empty _ _) (by simp [verts])
  rw [h.zero] at hh
  have hs : score E (merged Q P) = 0 := by omega
  let V := verts (total P) \ U
  have hd := h.outside V Finset.sdiff_disjoint
  have hv := pos_diff h.reduce.sub V
  have hx := (h.amend.admiss.mono (show M \ total P ⊆ M from Finset.sdiff_subset)).pos_bound V
  have hp := pot_reduction Q h.reduce.sub h.reduce.same
  have hb := bill_lower Q (M \ total P)
  rw [h.reduce.toPacking.residual_sum,hs]
  unfold norm
  dsimp [V] at *
  omega

lemma two (hk : k ≤ 1) : pot Q M ≤ 2 := by
  have hh := h.charge
  rw [←partition E Q U P] at hh
  have hs := h.elsewhere
  have hm := h.one
  rcases (native E U P).eq_empty_or_nonempty with he|hn
  · rw [he,Finset.sum_empty] at hh
    omega
  have := h.mainstream hn
  omega

lemma restored (hk : k = 0) (hp : 2 ≤ pot Q M) :
    Piece M ∧ PairCompatible M ∧ L Q M = 0 ∧ pot Q M = 2 := by
  have hh := h.charge
  rw [←partition E Q U P] at hh
  have hs := h.elsewhere
  have hm := h.one
  have he : native E U P = ∅ := by
    by_contra hn
    have := h.mainstream (Finset.nonempty_iff_ne_empty.mpr hn)
    omega
  rw [he,Finset.sum_empty] at hh
  have hf : foreign E U P = P := by
    refine Finset.Subset.antisymm (foreign_filter ..) ?_
    intro B hb
    exact mem_foreign.mpr ⟨hb,fun h' => by
      have hc := (mem_native (E:=E) (U:=U)).mpr ⟨hb,h'⟩
      rw [he] at hc
      simp at hc⟩
  have hx : M = total P :=
    (Finset.eq_of_subset_of_card_le h.reduce.sub
      (by have := Finset.card_sdiff_add_card_eq_card h.reduce.sub;omega)).symm
  rw [hf] at hh hs hm
  obtain ⟨B,hb⟩ := Finset.card_eq_one.mp (show P.card = 1 by omega)
  subst P
  rw [Finset.sum_singleton] at hh
  rw [total_singleton] at hx
  subst M
  have h₁ : B ∈ ({B} : Collection α) := Finset.mem_singleton_self _
  have h₂ := h.good B h₁
  have h₃ := h.amend.transfer (Finset.Subset.refl _)
  obtain ⟨ha,hb,hc,_⟩ := h₂.norm_eq h₃ (by
    have := h₂.norm h₃
    unfold residual at hh
    omega)
  exact ⟨h.reduce.piece _ h₁,ha,hc,hb⟩

end Rewired
end Liu757

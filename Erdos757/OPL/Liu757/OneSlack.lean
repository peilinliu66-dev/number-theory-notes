module

public import OPL.Liu757.Seam

@[expose] public section

/-!
# Recovery from one exterior position of slack
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


lemma Joined.full_sub (h : Joined M) (hs : B ⊆ M) (hn : B.Nonempty)
    (hc : (pos M (verts B)).card ≤ (pos B (verts B)).card) : M = B := by
  by_contra he
  have hd := pos_diff hs (verts B)
  have hw : (M \ B).Nonempty :=
    Finset.sdiff_nonempty.mpr (fun hh => he (Finset.Subset.antisymm hh hs))
  obtain ⟨u,hu,hu'⟩ := Finset.not_disjoint_iff.mp (h B hs hn hw)
  obtain ⟨e,he,hue⟩ := mem_verts.mp hu'
  have ht : 0 < (pos (M \ B) (verts B)).card :=
    Finset.card_pos.mpr ⟨(e,u),mem_pos.mpr ⟨he,hu,hue⟩⟩
  omega

lemma Good.hot (h : Good O F) (ht : Transfer E O F V)
    (hi : score E (layout O F) + (3:ℤ) ≤ Liu757.norm E O F V) :
    PairCompatible F ∧ pot O F = 2 ∧ L O F = 0 := by
  have hc := layout_change (chosen O F).1 ht.support ht.degrees
  rcases h.bound with he|⟨h₁,h₂,h₃⟩
  · unfold Liu757.norm at hi
    unfold excess L at he
    omega
  exact ⟨h₃,h₁,h₂⟩

namespace Rewired

variable (h : Rewired O E Q M U P k)
include h

lemma repay (hk : k ≤ 1) (hp : 2 ≤ pot Q M) (hj : Joined M) (hu : Disjoint (verts M) U) :
    Piece M ∧ PairCompatible M ∧ L Q M = 0 ∧ pot Q M = 2 := by
  have hh := h.charge
  rw [←partition E Q U P] at hh
  have hs := h.elsewhere
  have hm := h.one
  have hr : 3 ≤ ∑ B ∈ foreign E U P, residual E Q U B := by
    rcases (native E U P).eq_empty_or_nonempty with he|hn
    · rw [he,Finset.sum_empty] at hh;omega
    have := h.mainstream hn
    omega
  obtain ⟨B,hb⟩ := Finset.card_eq_one.mp (show (foreign E U P).card = 1 by omega)
  rw [hb,Finset.sum_singleton] at hr hh
  have hB : B ∈ P := (mem_foreign.mp (show B ∈ foreign E U P by simp [hb])).1
  have hi := (sub_total hB).trans h.reduce.sub
  have hg := h.good B hB
  have hb' := h.reduce.piece _ hB
  have ht := h.amend.transfer hi
  have H : M = B := by
    by_cases hhi : 4 ≤ residual E Q U B
    · obtain ⟨_,_,_,ha⟩ := hg.norm_eq ht (by
        have := hg.norm ht
        unfold residual at hhi
        omega)
      have hmax := pos_change (V:=verts B) (F:=M) (E:=E) (fun u hu' =>
        h.amend.count u (Finset.disjoint_left.mp hu ((verts_mono hi) hu')))
      rw [Finset.sdiff_eq_self_of_disjoint (hu.mono_left (verts_mono hi))] at ha
      exact hj.full_sub hi hb'.ne (hmax.trans_eq ha)
    have he : native E U P = ∅ := by
      by_contra hn
      have := h.mainstream (Finset.nonempty_iff_ne_empty.mpr hn)
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hn)
      omega
    rw [he,Finset.sum_empty] at hh
    have hm : M = total P := (Finset.eq_of_subset_of_card_le h.reduce.sub
      (by have := Finset.card_sdiff_add_card_eq_card h.reduce.sub;omega)).symm
    have hf : P = {B} := by
      rw [←hb]
      refine Finset.Subset.antisymm ?_ (foreign_filter ..)
      intro D hd
      exact mem_foreign.mpr ⟨hd,fun h' => by
        have hc := (mem_native (E:=E) (U:=U)).mpr ⟨hd,h'⟩
        rw [he] at hc
        simp at hc⟩
    rw [hm,hf,total_singleton]
  obtain ⟨h₁,h₂,h₃⟩ := hg.hot ht (by unfold residual at hr;omega)
  rw [H]
  exact ⟨hb',h₁,h₃,h₂⟩

end Rewired
end Liu757

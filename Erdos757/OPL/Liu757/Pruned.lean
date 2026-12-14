module

public import OPL.Liu757.Arms

@[expose] public section

/-!
# The three ports can be covered together; deletion splits interior and exterior
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}



lemma Ask.cost (h : Ask E U) (hc : Clean E) : τ E = τ (del E U) + U.card := by
  obtain ⟨T,hT,hu⟩ := h
  have ht : IsTransversal (del E U) (T \ U) := by
    intro e he
    obtain ⟨he,hd⟩ := mem_del.mp he
    obtain ⟨x,hx⟩ := hT.1 e he
    obtain ⟨hxe,hxt⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨hxe,Finset.mem_sdiff.mpr
      ⟨hxt,Finset.disjoint_left.mp hd hxe⟩⟩⟩
  have hh := Finset.card_sdiff_add_card_eq_card hu
  rw [hT.2] at hh
  exact (tau_del_le hc U).antisymm (by have := tau_le ht;omega)

def fieldRows (C : Family α) := del C (endsC C)
def backRows (E C : Family α) := del E (verts C)
noncomputable def innerPrice (O C : Family α) : ℤ := potOn O (fieldRows C) (verts C \ endsC C)
noncomputable def backPrice (O E C : Family α) : ℤ := potOn O (backRows E C) (verts E \ verts C)

lemma endsC_sub : endsC C ⊆ verts C := Finset.filter_subset ..

namespace Ribbon
variable (h : Ribbon O E Q Z C)
include h

lemma prescribe (hv : v ∈ verts C) (hx : x ∈ verts E) (hy : y ∈ verts E)
    (hxv : x ≠ v) (hyv : y ≠ v) : Ask E {v,x,y} := by
  have hc := h.calm hv
  have hs : x ∈ verts (del E {v}) :=
    hc.full.2.1.symm ▸ Finset.mem_sdiff.mpr ⟨hx,by simpa using hxv⟩
  have hs' : y ∈ verts (del E {v}) :=
    hc.full.2.1.symm ▸ Finset.mem_sdiff.mpr ⟨hy,by simpa using hyv⟩
  obtain ⟨T,hT,hx',hy'⟩ := hc.pc x hs y hs'
  have hd := (h.piece.crit.available h.piece.clean hc.here).drop h.piece.clean
  have ht : IsTransversal E (insert v T) := by simpa [Finset.union_comm] using hT.1.of_del
  refine ⟨insert v T,⟨ht,(Finset.card_insert_le ..).trans ?_ |>.antisymm (tau_le ht)⟩,?_⟩
  · rw [hT.2];omega
  exact Finset.insert_subset (by simp) (Finset.insert_subset (Finset.mem_insert_of_mem hx')
    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hy')))

lemma ask : Ask E (endsC C) := by
  obtain ⟨v,x,y,hvx,hvy,_,he⟩ := Finset.card_eq_three.mp h.three
  have hs : ({v,x,y}:Finset α) ⊆ verts C := he ▸ endsC_sub
  rw [he]
  exact h.prescribe (hs (by simp)) (verts_mono h.sub (hs (by simp)))
    (verts_mono h.sub (hs (by simp))) hvx.symm hvy.symm

lemma pruned : del E (endsC C) = fieldRows C ∪ backRows E C := by
  ext e
  simp only [fieldRows,backRows,mem_del,Finset.mem_union]
  constructor
  · rintro ⟨he,hd⟩
    by_cases hh : e ∈ C
    · exact .inl ⟨hh,hd⟩
    refine .inr ⟨he, Finset.disjoint_left.mpr ?_⟩
    intro x hx hv
    exact Finset.disjoint_left.mp hd hx (h.end_of (Finset.mem_sdiff.mpr ⟨he,hh⟩) hx hv)
  exact fun hh => hh.elim (fun h' => ⟨h.sub h'.1,h'.2⟩)
    (fun h' => ⟨h'.1,h'.2.mono_right endsC_sub⟩)

lemma split : τ E = τ (fieldRows C) + τ (backRows E C) + 3 := by
  have hf := h.piece.clean.mono ((del_subset C (endsC C)).trans h.sub)
  have hb := h.piece.clean.mono (del_subset E (verts C))
  rw [h.ask.cost h.piece.clean,h.pruned,h.three,fieldRows,backRows,tau_add hf hb
    ((verts_del_disjoint E (verts C)).symm.mono_left (verts_mono (del_subset ..)))]

end Ribbon
end Liu757

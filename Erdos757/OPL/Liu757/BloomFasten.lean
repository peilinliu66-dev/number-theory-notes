module

public import OPL.Liu757.Canopy

@[expose] public section

/-!
# Any petal closes under outside pairs and under outside contacts of any terminal row
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace Fleet
variable (p : Fleet α)
open Dock
attribute [local irreducible] f7


variable {C : Family α} {n : Fin 7}


namespace Bloom
variable {p : Fleet α} {σ : α → Family α} (h : p.Bloom σ)
include h


lemma common (hl : l ∈ p.tips) (hi : i ∈ verts (σ l)) (hi' : i ∉ p.tips)
    (hx : x ∈ verts (σ l)) (hx' : x ∉ p.tips) : ∃ e ∈ σ l, i ∈ e ∧ x ∈ e := by
  have hpet := h l hl
  have hh : ∀ j ∈ p.tips.erase l, deg (insert (p.tips.erase l) (σ l)) j = 2 := by
    intro j hj
    rw [hpet.twice hj,h.one hl hj]
  have hsub := verts_mono (Finset.subset_insert (p.tips.erase l) (σ l))
  have ha : i ∉ p.tips.erase l := fun hh => hi' (Finset.mem_of_mem_erase hh)
  have hb : x ∉ p.tips.erase l := fun hh => hx' (Finset.mem_of_mem_erase hh)
  obtain ⟨g,hg,hi,hx⟩ := hpet.shape.canopy _ (Finset.mem_insert_self ..) hh _ (hsub hi) ha _ (hsub hx) hb
  exact ⟨g,(Finset.mem_insert.mp hg).resolve_left (fun he => ha (he ▸ hi)),hi,hx⟩

lemma fasten (hl : l ∈ p.tips) (hi : i ∈ verts (σ l)) (hi' : i ∉ p.tips)
    (hg : g ∈ p.d.board) (hig : i ∈ g) (hh : ¬Disjoint g p.tips ∨
      ∃ j ∈ g, j ∈ verts (σ l) ∧ j ∉ p.tips ∧ i ≠ j) : g ∈ σ l := by
  rcases hh with hm|⟨j,hj,hx,hx',hn⟩
  · obtain ⟨s,hs,hs'⟩ := Finset.not_disjoint_iff.mp hm
    obtain ⟨k,hk,hg'⟩ := h.use hg hs' hs
    have hsame : k = l := by
      by_contra hn
      exact Finset.disjoint_left.mp (h.different hk hl hn).2
        (Finset.mem_sdiff.mpr ⟨subset_verts hg' hig,hi'⟩) (Finset.mem_sdiff.mpr ⟨hi,hi'⟩)
    exact hsame ▸ hg'
  obtain ⟨e,he,hi,hj'⟩ := h.common hl hi hi' hx hx'
  exact (linear_eq p.ring.ok.l3 ((h l hl).orig he) hg hi hig hj' hj hn) ▸ he

lemma apart (hl : l ∈ p.tips) : ¬p.T ⊆ verts (σ l) := by
  intro hh
  obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp p.ring.t3
  have hx : x ∈ p.T := by rw [he];simp
  have hy : y ∈ p.T := by rw [he];simp
  have H {i : α} (hi : i ∈ p.T) : i ∉ p.tips := Finset.disjoint_right.mp p.separated
    (Finset.mem_union_left _ (Finset.mem_union_right _ hi))
  obtain ⟨e,he,hx',hy'⟩ := h.common hl (hh hx) (H hx) (hh hy) (H hy)
  exact hxy (p.oneSide ((h _ hl).orig he) p.legs.a3 hx' hy' hx hy)

end Bloom

end Fleet
end Liu757


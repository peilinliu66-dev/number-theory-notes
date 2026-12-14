module

public import OPL.Liu757.BoundCommon

@[expose] public section

/-!
# A subcubic union differs from either copy in at most two edges
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Feud
variable (h : Feud O E Q Z A B)
include h


lemma common_size : (verts (A ∩ B)).card = (A ∩ B).card + 3 := by
  rw [h.flat]
  have := Finset.card_union_add_card_inter A B
  have := Finset.card_union_add_card_inter (verts A) (verts B)
  have := h.left.size
  have := h.right.size
  have ht := h.exact
  rw [verts_union] at ht;omega

lemma two : 2 ≤ (A ∩ B).card := by
  by_contra! hn
  have hz : ({Z}:Family α) ⊆ A ∩ B :=
    Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨h.left.mark h.toGlow,h.right.mark h.toGlow⟩)
  have he := Finset.eq_of_subset_of_card_le hz (by rw [Finset.card_singleton];omega)
  have ht := h.common_size
  have hh : verts ({Z}:Family α) = Z := by ext;simp [mem_verts]
  rw [←he,hh,Finset.card_singleton,h.triple] at ht
  omega

lemma short (hc : (A ∩ B).card ≤ 3) :
    ((A ∩ B).card = 2 ∧ ∃ x ∈ verts (A ∩ B), deg (A ∩ B) x = 2 ∧ deg A x = 3) ∨
    ((A ∩ B).card = 3 ∧ A.card = 5) := by
  refine h.left.toAvatar.short Finset.inter_subset_left h.two hc h.common_size.le ?_
  intro x hx hd
  rw [h.flat] at hx
  obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hx
  have := h.contact hx hy
  have := h.right.degree hy
  omega

lemma three : 3 ≤ (A ∩ B).card := by
  by_contra! hn
  obtain ⟨ha,x,hx,hx',hd⟩ := (h.short (by omega)).resolve_right (by omega)
  have hb := h.flip.short (by rw [Finset.inter_comm];omega)
  rw [Finset.inter_comm] at hb
  obtain ⟨_,y,hy,hy',hd'⟩ := hb.resolve_right (by omega)
  have he : x = y := by
    by_contra hne
    have hall : ∀ z, deg (A ∩ B) z = 2 → ∀ e ∈ A ∩ B, z ∈ e := by
      intro z hz e he
      have hs : fan (A ∩ B) z ⊆ A ∩ B := fun _ hh => (mem_fan.mp hh).1
      have h₁ := Finset.eq_of_subset_of_card_le hs (by rw [fan,inc_singleton,ha,hz])
      exact (mem_fan.mp (h₁.symm ▸ he : e ∈ fan (A ∩ B) z)).2
    obtain ⟨e,he,f,hf,hne'⟩ := Finset.one_lt_card.mp (show 1 < (A ∩ B).card by omega)
    exact hne' (linear_eq h.lin (h.left.sub (Finset.mem_inter.mp he).1)
      (h.left.sub (Finset.mem_inter.mp hf).1) (hall x hx' e he) (hall x hx' f hf)
      (hall y hy' e he) (hall y hy' f hf) hne)
  subst y
  rw [h.flat] at hx
  obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hx
  have := h.contact hx hy
  omega

lemma span_size : (A ∪ B).card ≤ B.card + 2 := by
  have := h.three
  have := h.left.size
  have := Finset.card_union_add_card_inter A B
  by_cases hh : (A ∩ B).card = 3
  · have := h.short hh.le;omega
  omega

lemma lines : (A ∪ B).card ≤ A.card + 2 := by
  rw [Finset.union_comm]; exact h.flip.span_size

lemma old_count : (A ∪ B).card ≤ 8 := h.lines.trans (by have := h.left.size;omega)

lemma locked (hx : x ∈ verts (A ∪ B)) (hd : deg (A ∪ B) x = 3) :
    deg E x = 3 := by
  refine le_antisymm (h.essential hx ?_) (hd.ge.trans (deg_subset h.union_in x))
  intro D g
  by_contra hn
  have hs : D ⊆ del (A ∪ B) {x} := by
    intro e he
    exact mem_del.mpr ⟨h.captive g he,Finset.disjoint_singleton_right.mpr
      (fun h' => hn (subset_verts he h'))⟩
  have hm := Finset.card_le_card hs
  have hk := g.size
  have ht := h.old_count
  have hd' := inc_card_add_del (A ∪ B) {x}
  rw [inc_singleton] at hd'
  have he := Finset.eq_of_subset_of_card_le hs (by omega)
  have hp : verts (A ∪ B) \ {x} ⊆ verts D := by
    intro y hy
    obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hy
    rw [he]
    exact linear_survive (h.lin.mono h.circ.sub) (h.circ.degree h.lin hy)
      hy (fun h => hn (Finset.mem_singleton.mpr h))
  have := Finset.card_le_card hp
  rw [Finset.sdiff_singleton_eq_erase,Finset.card_erase_of_mem hx] at this
  have := h.exact
  omega

end Feud
end Liu757

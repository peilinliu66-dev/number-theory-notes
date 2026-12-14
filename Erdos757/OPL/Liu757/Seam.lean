module

public import OPL.Liu757.Bodice

@[expose] public section

/-!
# The residual graph is connected at exact potential minus four
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Braces

variable (h : Braces O E e x y z f g)
include h


lemma joined : Joined (del E e) := by
  intro B hb hn hn' hd
  have hc : del E e \ B ⊆ del E e := Finset.sdiff_subset
  have he := Finset.sdiff_sdiff_eq_self hb
  have hd' : Disjoint (verts (del E e \ B)) (verts (del E e \ (del E e \ B))) := by
    rw [he];exact hd.symm
  obtain ⟨u,hu,hbu⟩ := h.outside hb hn hd
  obtain ⟨v,hv,hcv⟩ := h.outside hc hn' hd'
  obtain ⟨T,ht,huT,hvT,hs⟩ := h.two hu hv
  have ht₁ := (ht.mono hb).inter_verts
  have ht₂ := (ht.mono hc).inter_verts
  have h₁ : τ B < (T ∩ verts B).card := by
    by_contra! hk
    exact h.contact hu hb hbu hd ⟨_,optimal ht₁ hk,Finset.mem_inter.mpr ⟨huT,hbu⟩⟩
  have h₂ : τ (del E e \ B) < (T ∩ verts (del E e \ B)).card := by
    by_contra! hk
    exact h.contact hv hc hcv hd' ⟨_,optimal ht₂ hk,Finset.mem_inter.mpr ⟨hvT,hcv⟩⟩
  have hh := tau_add (h.clean.mono hb) (h.clean.mono hc) hd
  rw [Finset.union_sdiff_of_subset hb] at hh
  have hp : (T ∩ verts B) ∪ (T ∩ verts (del E e \ B)) ⊆ T :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hk := Finset.card_le_card hp
  rw [Finset.card_union_of_disjoint
    (hd.mono Finset.inter_subset_right Finset.inter_subset_right)] at hk
  omega

lemma cost : pot O (del E e) = -4 := by
  have hb : bill O {e,f,g} = 6 := by
    simp [bill,h.left.apart.symm,h.right.apart.symm,h.fg,
      h.fail.admiss.ordinary_fee h.cut.edge h.cut.exact.2.1,
      h.fail.admiss.ordinary_fee h.left.member h.left.regular,
      h.fail.admiss.ordinary_fee h.right.member h.right.regular]
  rw [pot_sub O (del_subset E e),inc_del,h.inc,hb,h.room,
    Finset.sdiff_sdiff_eq_self (subset_verts h.cut.edge),h.cut.size,h.fail.exact,←h.tau]
  omega

lemma not_inside (hI : I ∈ del E e) (hs : I ⊆ sleeve f g y z) : False := by
  obtain ⟨T,ht⟩ := h.clean.opt
  obtain ⟨u,hu⟩ := ht.1 I hI
  obtain ⟨hu,hut⟩ := Finset.mem_inter.mp hu
  exact h.unpaid (hs hu) ⟨_,ht,hut⟩

end Braces

lemma Joined.extend (h : Joined G) (hs : G ⊆ M) (hc : Clean M) (hv : verts M ⊆ verts G) :
    Joined M := by
  intro B hb hn hn' hd
  obtain ⟨e,he⟩ := hn
  obtain ⟨x,hx⟩ := hc _ (hb he)
  obtain ⟨f,hf⟩ := hn'
  obtain ⟨y,hy⟩ := hc _ (Finset.mem_sdiff.mp hf).1
  have xx := subset_verts he hx
  have yy := subset_verts hf hy
  apply Finset.disjoint_left.mp hd _ yy
  apply h.spread (· ∈ verts B) (hv (verts_mono hb xx))
    (hv (verts_mono Finset.sdiff_subset yy)) _ xx
  intro e he x hx hx' y hy
  by_cases hh : e ∈ B
  · exact subset_verts hh hy
  exact False.elim (Finset.disjoint_left.mp hd hx'
    (subset_verts (Finset.mem_sdiff.mpr ⟨hs he,hh⟩) hx))

end Liu757

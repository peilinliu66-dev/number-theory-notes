module

public import OPL.Liu757.VaultWhole

@[expose] public section

/-!
# A compressed pair forces two genuinely different pieces
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B M Q K H J : Family α} {P S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m : ℕ}



variable {u v i l : α}


namespace Vault.Sound
variable {d : Vault α} (h : d.Sound) (hp : Reduces d.M P)
include h hp

lemma pair_head (hc : d.c = 1) (he : e ∈ d.old) (ht : e.card = 2)
    (hx : d.x ∈ e) (honly : ∀ I ∈ d.M, d.x ∈ I → I = e ∨ I = d.V)
    (hf : f ∈ d.old) (hne : e ≠ f) (hl : ¬Disjoint e f) :
    d.V ∈ total P := by
  by_contra hn
  obtain ⟨_,_,_,hs⟩ := h.tight_count hp hc
  obtain ⟨D,hd,he'⟩ := mem_total.mp (hs he)
  obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp hl
  have hf' := hp.toPacking.used hd (hs hf) (subset_verts he' hi) hj
  have hl' : Pendant D e d.x := by
    refine ⟨he',hx,?_⟩
    intro I hI hix
    exact (honly I (hp.sub (sub_total hd hI)) hix).resolve_right
      (fun ht => hn (ht ▸ sub_total hd hI))
  have htwo : 1 < D.card := Finset.one_lt_card.mpr ⟨e,he',f,hf',hne⟩
  have hb := (hp.piece _ hd).ports he' htwo
  have hs' : e ∩ verts (D.erase e) ⊆ e.erase d.x := by
    intro y hy
    obtain ⟨hy,hv⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_erase.mpr ⟨fun hh => hl'.isolated (hh ▸ hv),hy⟩
  have := hb.trans (Finset.card_le_card hs')
  have := Finset.card_erase_add_one hx
  omega

lemma split (hc : d.c = 1) (hv : d.V ∈ total P) :
    ∃ D F, d.M = D ∪ F ∧ d.V ∈ D ∧ d.L ∈ F ∧ Disjoint (verts D) (verts F) := by
  obtain ⟨hj,hn,hl,_⟩ := h.tight_count hp hc
  have ha := lost_eq.mpr hv
  have hb := (h.muster hp).1
  have ha' : d.a P = 0 := ha
  have htotal : d.M = total P := Finset.Subset.antisymm
    (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp
      (by rw [h.refund,hj,ha',hb]))) hp.sub
  obtain ⟨D,hd,he⟩ := mem_total.mp hv
  obtain ⟨F,hf,hne⟩ := Finset.exists_mem_ne (show 1 < P.card by omega) D
  have heq : P = {D,F} := by
    apply Eq.symm
    exact Finset.eq_of_subset_of_card_le (Finset.insert_subset hd
      (Finset.singleton_subset_iff.mpr hf)) (by rw [Finset.card_pair hne.symm];omega)
  have hc' := hp.disj hd hf hne.symm
  refine ⟨D,F,?_,he,?_,hc'⟩
  · rw [htotal,heq];simp [total]
  have hm : F ∈ d.R P := by rw [h.only hp];exact hf
  have ht := (mem_foreign.mp hm).2
  obtain ⟨I,hI,hk⟩ := Finset.not_subset.mp ht
  have hi := h.visible I (hp.sub (sub_total hf hI)) hk
  obtain ⟨i,hi,hc⟩ := Finset.not_disjoint_iff.mp hi
  have hv := (Finset.mem_union.mp hc).resolve_left
    (fun hh => Finset.disjoint_left.mp hc' (subset_verts he hh) (subset_verts hI hi))
  exact hp.toPacking.used hf hl (subset_verts hI hi) hv
end Vault.Sound
end Liu757

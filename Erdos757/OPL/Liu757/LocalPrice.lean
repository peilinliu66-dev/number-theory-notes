module

public import OPL.Liu757.Arms

@[expose] public section

/-!
# Using the full capacities on a smaller family and charging all isolated vertices
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma Packing.local_slots (hp : Packing P) (hh : Piece H) (hs : H ⊆ E) (hi : Inside H P)
    (hk : K ⊆ H) (hd : Disjoint (verts K) (verts (total P))) (hne : K.card < H.card) :
    assignments E P + (total P).card + K.card + 1 ≤ H.card := by
  rcases P.eq_empty_or_nonempty with rfl|hn
  · simpa [assignments] using Nat.succ_le_of_lt hne
  have hc : ∀ B ∈ P, Capacity H B (seats E B) := by
    intro B hb L hL hmeet hcard
    exact (seats_spec (hp.piece _ hb) E).2.2 L (hL.trans
      (Finset.sdiff_subset_sdiff hs (Finset.Subset.refl _))) hmeet hcard
  have h1 := hp.strict hi hh hn hc
  have heq : Disjoint (total P) K := by
    apply Finset.disjoint_left.mpr
    intro e he hk
    obtain ⟨x,hx⟩ := hh.clean _ (hi.sub he)
    exact Finset.disjoint_left.mp hd (subset_verts hk hx) (subset_verts he hx)
  have hsub : links H P ⊆ H \ (total P ∪ K) := by
    intro e he
    obtain ⟨he,hb,hn⟩ := mem_links.mp he
    exact Finset.mem_sdiff.mpr ⟨he,fun hh =>
      (Finset.mem_union.mp hh).elim hb (fun hk => hn (hd.mono_left (subset_verts hk)))⟩
  have h2 := Finset.card_le_card hsub
  have h3 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hi.sub hk)
  rw [Finset.card_union_of_disjoint heq] at h3
  unfold assignments
  omega

namespace Ribbon
variable (h : Ribbon O E Q Z C)
include h

lemma bill (hs : D ⊆ E ∩ O) : Liu757.bill O D = 2 * D.card := by
  rw [Liu757.bill,Nat.mul_comm]
  exact Finset.sum_const_nat (fun e he => by
    simp [fee,h.lin.card3 _ (hs he),(Finset.mem_inter.mp (hs he)).2])

lemma inside_charge (hs : F ⊆ C) (hf : F ⊂ E) (ha : Admiss O F)
    (hu : verts F ⊆ U) (hr : Reduces F P) :
    6 * potOn O F U + 6 * ((F \ total P).card : ℤ) + 18 * (U \ verts (total P)).card ≤
      6 * ((U.card : ℤ) - F.card) + 3 * assignments E P := by
  have hi := reduces_inside hr hf
  have hg : ∀ B ∈ P, Good O B := fun B hb => h.ih _ _ (measure_lt (hi B hb))
    (ha.mono ((sub_total hb).trans hr.sub)) (hr.piece _ hb)
  have hp := h.sharp.total_price hr.toPacking hi hg
  have hv := verts_mono (hr.sub.trans hs)
  have hd := pos_diff hi.sub (verts (total P))
  have he : (pos E (verts (total P))).card = (verts (total P)).card * 3 := by
    rw [pos_right]
    exact Finset.sum_const_nat (fun _ hx => h.total_degree (hv hx))
  rw [he,pos_right (total P),l3_weight (h.linear.mono (hr.sub.trans hs))] at hd
  have h1 := Finset.card_sdiff_add_card_eq_card hr.sub
  have h2 := Finset.card_sdiff_add_card_eq_card ((verts_mono hr.sub).trans hu)
  have h3 := bill_diff O hr.sub
  have h4 := bill_lower O (F \ total P)
  have h5 := hr.same
  unfold pot potOn ports at *
  omega

end Ribbon
end Liu757

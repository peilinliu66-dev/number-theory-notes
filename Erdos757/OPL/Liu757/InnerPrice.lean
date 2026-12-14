module

public import OPL.Liu757.Pruned
public import OPL.Liu757.LocalPrice

@[expose] public section

/-!
# Exact account for the interior and exterior of the circuit
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Ribbon
variable (h : Ribbon O E Q Z C)
include h


lemma three_cost : pot O E = 3 := by
  obtain ⟨v,hv,_⟩ := h.anchor
  have hc := h.calm hv
  obtain ⟨P,hr⟩ := hc.clear.clean.reduce
  obtain ⟨ht,_,_,hh⟩ := (h.point hc.here hc.clear hr).full h.high hc.cub
  rw [ht,hc.cost'] at hh
  have := h.high
  omega

lemma contacts : C ⊆ Inc E (verts C) := by
  intro e he
  obtain ⟨x,hx⟩ := h.piece.clean _ (h.sub he)
  exact mem_inc.mpr ⟨h.sub he, Finset.not_disjoint_iff.mpr ⟨x,hx,subset_verts he hx⟩⟩

lemma ordinary_at : Inc E (verts C) ⊆ E ∩ O := by
  intro e he
  obtain ⟨he,hv⟩ := mem_inc.mp he
  obtain ⟨x,hx,hxc⟩ := Finset.not_disjoint_iff.mp hv
  exact Finset.mem_inter.mpr ⟨he,(h.calm hxc).ordinary (mem_fan.mpr ⟨he,hx⟩)⟩

lemma port_count : (Inc E (verts C)).card = C.card + 3 := by
  have hp := pos_diff h.sub (verts C)
  have hu : pos (E \ C) (verts C) = pos (Inc E (verts C) \ C) (verts C) := by
    ext p
    apply Iff.intro
    · intro hh
      obtain ⟨he,hc,hx⟩ := mem_pos.mp hh
      obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
      exact mem_pos.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_inc.mpr
        ⟨he,Finset.not_disjoint_iff.mpr ⟨_,hx,hc⟩⟩,hn⟩,hc,hx⟩
    exact fun hh => pos_mono (Finset.sdiff_subset_sdiff
      (Finset.filter_subset _ _) (Finset.Subset.refl _)) (Finset.Subset.refl _) hh
  have hm : ∀ e ∈ Inc E (verts C) \ C, (e ∩ verts C).card = 1 := by
    intro e he
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
    obtain ⟨he,ht⟩ := mem_inc.mp he
    obtain ⟨x,hx,hc⟩ := Finset.not_disjoint_iff.mp ht
    exact h.no_double (Finset.mem_sdiff.mpr ⟨he,hn⟩) hx hc
  rw [hu,pos_left,Finset.sum_const_nat hm,Nat.mul_one,pos_right C,l3_weight h.linear,
    pos_right,Finset.sum_const_nat (fun x hx => h.total_degree hx)] at hp
  have := Finset.card_sdiff_add_card_eq_card h.contacts
  have := h.exact
  omega

lemma field_sub : fieldRows C ⊂ C :=
  pin_delete endsC_sub (Finset.card_pos.mp (by rw [h.three];decide))

lemma field_admiss : Admiss O (fieldRows C) := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (endsC C).card by rw [h.three];decide)
  apply (h.guarded _ (endsC_sub hx)).mono
  intro e he
  exact mem_del.mpr ⟨h.sub (mem_del.mp he).1,(mem_del.mp he).2.mono_right
    (Finset.singleton_subset_iff.mpr hx)⟩

lemma field_room : verts (fieldRows C) ⊆ verts C \ endsC C :=
  fun _ hh => Finset.mem_sdiff.mpr ⟨verts_mono h.field_sub.1 hh,
    Finset.disjoint_left.mp (verts_del_disjoint _ _) hh⟩

lemma back_sum :
    innerPrice O C + backPrice O E C + 12 = 2 * ((C.card : ℤ) - (fieldRows C).card) := by
  have hcost := h.three_cost
  have hv := Finset.card_sdiff_add_card_eq_card (verts_mono h.sub)
  have hu := Finset.card_sdiff_add_card_eq_card (endsC_sub (C:=C))
  have hb := bill_diff O (show backRows E C ⊆ E from del_subset ..)
  rw [backRows,inc_del,h.bill h.ordinary_at,h.port_count] at hb
  have ht := h.split
  have hf := h.bill (h.field_sub.1.trans h.circ.sub)
  have := h.three
  unfold innerPrice backPrice pot potOn backRows at *
  omega

lemma field_loss : (fieldRows C).card + 4 ≤ C.card := by
  have := h.size
  have := h.exact
  have hi := Finset.card_sdiff_add_card_eq_card (endsC_sub (C:=C))
  have := h.three
  rcases (fieldRows C).eq_empty_or_nonempty with hz|hn
  · rw [hz,Finset.card_empty];omega
  have := h.circ.proper _ h.field_sub hn
  have := Finset.card_le_card h.field_room
  omega

lemma exterior : -7 ≤ backPrice O E C := by
  obtain ⟨P,hr⟩ := h.field_admiss.clean.reduce
  have hf := Finset.ssubset_of_ssubset_of_subset h.field_sub h.sub
  have hc := h.inside_charge h.field_sub.1 hf h.field_admiss h.field_room hr
  have hd : Disjoint (verts (E \ C)) (verts (total P)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨g,hg,hig⟩ := mem_verts.mp hi
    obtain ⟨hxc,hn⟩ := Finset.mem_sdiff.mp (h.field_room (verts_mono hr.sub hj))
    exact hn (h.end_of hg hig hxc)
  have hu := Finset.card_sdiff_add_card_eq_card h.sub
  have hn := hr.toPacking.local_slots h.piece (Finset.Subset.refl _) (reduces_inside hr hf)
    Finset.sdiff_subset hd (by have := Finset.card_pos.mpr h.circ.ne;omega)
  have := Finset.card_sdiff_add_card_eq_card hr.sub
  have := Finset.card_sdiff_add_card_eq_card (endsC_sub (C:=C))
  have := h.exact
  have := h.three
  have := h.field_loss
  have hh := h.back_sum
  unfold innerPrice at hh
  omega

end Ribbon
end Liu757

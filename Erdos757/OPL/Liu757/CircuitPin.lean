module

public import OPL.Liu757.Circuit

@[expose] public section

/-!
# A circuit survives a deletion of degree at most three
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma linear_eq (hl : IsL3 H) (he : e ∈ H) (hf : f ∈ H) (hx : x ∈ e) (hx' : x ∈ f)
    (hy : y ∈ e) (hy' : y ∈ f) (hne : x ≠ y) : e = f := by
  by_contra hn
  have hh := hl.linear _ he _ hf hn
  have hk := Finset.card_le_card (show ({x,y}:Finset α) ⊆ e ∩ f from
    Finset.insert_subset (Finset.mem_inter.mpr ⟨hx,hx'⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hy,hy'⟩)))
  rw [Finset.card_pair hne] at hk
  omega

lemma linear_survive (hl : IsL3 H) (h2 : 2 ≤ deg H x) (hx : x ∈ verts H) (hne : x ≠ v) :
    x ∈ verts (del H {v}) := by
  by_contra hn
  have hu : ∀ e ∈ H, x ∈ e → v ∈ e := by
    intro e he hxe
    by_contra hv
    exact hn (subset_verts (mem_del.mpr ⟨he,by simpa using hv⟩) hxe)
  obtain ⟨e,he,hxe⟩ := mem_verts.mp hx
  have hk := (pendant_iff (E:=H) (x:=x)).mp ⟨e,he,hxe,
    fun {g} hg hxg => linear_eq hl hg he hxg hxe (hu g hg hxg) (hu e he hxe) hne⟩
  omega

namespace GapCircuit
variable (h : GapCircuit H C)
include h

lemma many (hl : IsL3 H) : 1 < C.card := by
  obtain ⟨e,he⟩ := h.ne
  have hh := Finset.card_le_card (subset_verts he)
  rw [hl.card3 _ (h.sub he)] at hh
  have := h.low
  omega

lemma degree (hl : IsL3 H) (hx : x ∈ verts C) : 2 ≤ deg C x := by
  have hh := deg_pos hx
  by_contra! hu
  obtain ⟨e,hp⟩ := pendant_iff.mpr (show deg C x = 1 by omega)
  have hd := Finset.card_erase_add_one hp.edge
  have := h.many hl
  have hk := h.proper _ (Finset.erase_ssubset hp.edge) (Finset.card_pos.mp (by omega))
  have hm := Finset.card_le_card (Finset.insert_subset hx (verts_mono (Finset.erase_subset e C)))
  rw [Finset.card_insert_of_notMem hp.isolated] at hm
  have := h.low
  omega

lemma unite (hv : v ∈ verts C) (hd : deg C v ≤ 3) : Joined (del C {v}) := by
  intro F hs hn hn' hdis
  have hp := pin_delete (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty _)
  have hf := h.proper _ (Finset.ssubset_of_subset_of_ssubset hs hp) hn
  have hg := h.proper _ (Finset.ssubset_of_subset_of_ssubset Finset.sdiff_subset hp) hn'
  have ha := Finset.card_sdiff_add_card_eq_card hs
  have hb := inc_card_add_del C {v}
  rw [inc_singleton] at hb
  have hh := Finset.card_le_card (Finset.insert_subset hv (verts_mono (del_subset C {v})))
  rw [Finset.card_insert_of_notMem (not_del C v)] at hh
  have he : verts F ∪ verts (del C {v} \ F) = verts (del C {v}) := by
    rw [←verts_union,Finset.union_sdiff_of_subset hs]
  have hk := Finset.card_union_of_disjoint hdis
  rw [he] at hk
  have := h.low
  omega

lemma planted (hs : H ⊆ E) (hl : IsL3 H) (hv : v ∈ verts C) (hd : deg E v ≤ 3) :
    Planted E v C := by
  refine ⟨h.sub.trans hs,h.degree hl hv,h.unite hv
    ((deg_subset (h.sub.trans hs) v).trans hd),?_⟩
  intro x hx
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  exact linear_survive (hl.mono h.sub) (h.degree hl hx) hx (by simpa using hn)

end GapCircuit
end Liu757

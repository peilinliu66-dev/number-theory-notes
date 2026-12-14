module

public import OPL.Liu757.Deficit

@[expose] public section

/-!
# A tight circuit deletion cannot have value two without pair compatibility
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma Sparse.connected (h : Sparse H) (hl : (verts H).card ≤ H.card + 3) : Joined H := by
  intro F hs hn hn' hd
  have := h F hs hn
  have := h _ Finset.sdiff_subset hn'
  have := Finset.card_sdiff_add_card_eq_card hs
  have hh := Finset.card_union_of_disjoint hd
  rw [←verts_union,Finset.union_sdiff_of_subset hs] at hh
  omega

lemma Packing.single (hp : Packing P) (hn : (total P).Nonempty)
    (hj : Joined (total P)) : Piece (total P) := by
  obtain ⟨B,hb,hsub⟩ := hp.carries (Finset.Subset.refl _) hn hj
  rw [Finset.Subset.antisymm hsub (sub_total hb)]
  exact hp.piece _ hb

lemma Modest.mono (h : Modest O E) (hf : F ⊆ E) : Modest O F :=
  ⟨h.adm.mono hf,hf.trans h.plain,fun x hx =>
    (deg_subset hf _).trans (h.low _ (verts_mono hf hx))⟩

namespace Ribbon
variable (h : Ribbon O E Q Z C)
include h

lemma xrows (hx : x ∈ endsC C) : (del C {x}).card + 2 = C.card := by
  have hh := inc_card_add_del C {x}
  rw [inc_singleton,(mem_endsC.mp hx).2,Nat.add_comm] at hh
  exact hh

lemma xsupport (hx : x ∈ verts C) : verts (del C {x}) = verts C \ {x} :=
  Finset.Subset.antisymm
    (fun _ hu => Finset.mem_sdiff.mpr ⟨verts_mono (del_subset ..) hu,
      Finset.disjoint_left.mp (verts_del_disjoint ..) hu⟩)
    (h.planted hx).covers

lemma xgap (hx : x ∈ endsC C) : (verts (del C {x})).card = (del C {x}).card + 2 := by
  have hxc := endsC_sub hx
  have hh := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hxc)
  rw [Finset.card_singleton,←h.xsupport hxc] at hh
  have := h.xrows hx; have := h.exact
  omega

lemma xinside (hx : x ∈ endsC C) : del C {x} ⊂ del E {x} := by
  have hs : del C {x} ⊆ del E {x} := fun _ he =>
    mem_del.mpr ⟨h.sub (mem_del.mp he).1,(mem_del.mp he).2⟩
  have he := inc_card_add_del E {x}
  rw [inc_singleton,h.total_degree (endsC_sub hx)] at he
  have hb := inc_card_add_del E (verts C)
  rw [h.port_count] at hb
  have := h.xrows hx
  exact ⟨hs,fun hh => by have := Finset.card_le_card hh;omega⟩

lemma xclean (hx : x ∈ endsC C) : Modest O (del C {x}) :=
  ⟨(h.guarded _ (endsC_sub hx)).mono (h.xinside hx).1,(del_subset ..).trans h.ord,
    fun _ hi => (deg_subset (del_subset ..) _).trans (h.c_bounded (verts_mono (del_subset ..) hi))⟩

lemma xslots (hx : x ∈ endsC C) (hr : Reduces (del C {x}) P) :
    assignments E P ≤ (del C {x} \ total P).card + 1 := by
  have hi := h.xinside hx
  have hv := endsC_sub hx
  have hc := inc_card_add_del E (verts C)
  rw [h.port_count] at hc
  have he := inc_card_add_del E {x}
  rw [inc_singleton,h.total_degree hv] at he
  have := h.xrows hx
  have hh : backRows E C ⊆ del E {x} := fun _ hg => mem_del.mpr ⟨(mem_del.mp hg).1,
    (mem_del.mp hg).2.mono_right (Finset.singleton_subset_iff.mpr hv)⟩
  have hd : Disjoint (verts (backRows E C)) (verts (total P)) :=
    (verts_del_disjoint E (verts C)).mono_right (verts_mono (hr.sub.trans (del_subset ..)))
  have hn := hr.toPacking.local_slots (h.calm hv).unit (del_subset E {x}) (reduces_inside hr hi)
    hh hd (by unfold backRows; omega)
  have := Finset.card_sdiff_add_card_eq_card hr.sub
  unfold backRows at hn
  omega

lemma xgood (hx : x ∈ endsC C) (hp : 2 ≤ pot O (del C {x})) :
    PairCompatible (del C {x}) := by
  have ha := h.xclean hx
  obtain ⟨P,hr⟩ := ha.adm.clean.reduce
  have hn := h.xgap hx
  have hq := h.xslots hx hr
  have he := h.calm (endsC_sub hx)
  have hs := Finset.ssubset_of_ssubset_of_subset (h.xinside hx) (del_subset E {x})
  have hprice := h.inside_charge (del_subset ..) hs ha.adm (Finset.Subset.refl _) hr
  have h1 : (del C {x} \ total P).card ≤ 1 := by unfold pot at hp;omega
  have h2 := Finset.card_sdiff_add_card_eq_card hr.sub
  have h3 := Finset.card_le_card (verts_mono hr.sub)
  have hsmall : (verts (total P)).card ≤ (total P).card + 3 := by omega
  have hne : (total P).Nonempty := by
    have := h.xrows hx
    have := h.size
    have := h.exact
    exact Finset.card_pos.mp (by omega)
  have hb := ha.mono hr.sub
  have hu := hr.toPacking.single hne (Sparse.connected hb.inq.gap hsmall)
  have hg := h.ih O _ (measure_lt (Finset.ssubset_of_subset_of_ssubset hr.sub hs)) hb.adm hu
  have hw := hb.weak hg hsmall
  have hx' := pot_reduction O hr.sub hr.same
  have := bill_lower O (del C {x} \ total P)
  have hh : total P = del C {x} := Finset.eq_of_subset_of_card_le hr.sub (by omega)
  rw [hh] at hg
  exact ha.tight hg hn.le hp

end Ribbon
end Liu757

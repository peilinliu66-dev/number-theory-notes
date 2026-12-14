module

public import OPL.Liu757.ThinStem

@[expose] public section

/-!
# The residual side has no isolated contacts and every part has one
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Braces

variable (h : Braces O E e x y z f g)
include h


lemma kept : sleeve f g y z ⊆ verts (del E e) := by
  intro u hu
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < ((sleeve f g y z).erase u).card by
    have := Finset.card_erase_add_one hu
    have := h.three
    omega)
  obtain ⟨hn,hv⟩ := Finset.mem_erase.mp hv
  obtain ⟨T,ht,hu,hv',hc⟩ := h.two hu hv
  by_contra hnu
  have hs : IsTransversal (del E e) (T.erase u) := by
    intro I hI
    obtain ⟨w,hw⟩ := ht I hI
    obtain ⟨hi,hw⟩ := Finset.mem_inter.mp hw
    exact ⟨_,Finset.mem_inter.mpr ⟨hi,Finset.mem_erase.mpr
      ⟨fun heq => hnu (heq ▸ subset_verts hI hi),hw⟩⟩⟩
  exact h.unpaid hv ⟨_,optimal hs (by have := Finset.card_erase_add_one hu;omega),
    Finset.mem_erase.mpr ⟨hn,hv'⟩⟩

lemma room : verts (del E e) = verts E \ e := by
  ext u
  constructor
  · exact fun hu => Finset.mem_sdiff.mpr ⟨verts_mono (del_subset ..) hu,
      Finset.disjoint_left.mp (verts_del_disjoint ..) hu⟩
  intro hu
  obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨I,hI,hi⟩ := mem_verts.mp hu
  by_cases hd : Disjoint I e
  · exact subset_verts (mem_del.mpr ⟨hI,hd⟩) hi
  obtain ⟨w,hw,hwe⟩ := Finset.not_disjoint_iff.mp hd
  rcases h.choices hI hw hwe with rfl|rfl|rfl
  · contradiction
  · exact h.kept (h.arm hi hn)
  exact h.flip.kept (h.flip.arm hi hn)

lemma outside (hB : B ⊆ del E e) (hne : B.Nonempty)
    (hd : Disjoint (verts B) (verts (del E e \ B))) :
    ∃ u ∈ sleeve f g y z, u ∈ verts B := by
  have hb := hB.trans (del_subset ..)
  have hn : (E \ B).Nonempty := ⟨e,Finset.mem_sdiff.mpr ⟨h.cut.edge,
    fun he => Finset.disjoint_left.mp (mem_del.mp (hB he)).2 h.root h.root⟩⟩
  obtain ⟨u,hu,h'⟩ := Finset.not_disjoint_iff.mp (h.fail.piece.joined B hb hne hn)
  have hnu := Finset.disjoint_left.mp (verts_del_disjoint E e) (verts_mono hB hu)
  obtain ⟨I,hi,hui⟩ := mem_verts.mp h'
  obtain ⟨hi,hb⟩ := Finset.mem_sdiff.mp hi
  by_cases hde : Disjoint I e
  · exact False.elim (Finset.disjoint_left.mp hd hu (subset_verts
      (Finset.mem_sdiff.mpr ⟨mem_del.mpr ⟨hi,hde⟩,hb⟩) hui))
  obtain ⟨w,hw,hwe⟩ := Finset.not_disjoint_iff.mp hde
  refine ⟨u,?_,hu⟩
  rcases h.choices hi hw hwe with rfl|rfl|rfl
  · contradiction
  · exact h.arm hui hnu
  unfold sleeve
  rw [Finset.union_comm]
  exact h.flip.arm hui hnu

lemma contact (hu : u ∈ sleeve f g y z) (hb : B ⊆ del E e) (hv : u ∈ verts B)
    (hd : Disjoint (verts B) (verts (del E e \ B))) : ¬Available B u := by
  rintro ⟨T,ht,huT⟩
  obtain ⟨W,hw⟩ := (h.clean.mono (Finset.sdiff_subset (s:=del E e) (t:=B))).opt
  have hh := tau_add (h.clean.mono hb) (h.clean.mono (Finset.sdiff_subset (t:=B))) hd
  have hp := ht.1.union hw.1
  rw [Finset.union_sdiff_of_subset hb] at hp hh
  exact h.unpaid hu ⟨_,optimal hp ((Finset.card_union_le ..).trans_eq
    (by rw [ht.2,hw.2,hh])),Finset.mem_union_left _ huT⟩

end Braces
end Liu757

module

public import OPL.Liu757.EqualBill

@[expose] public section

/-!
# End rows and the forbidden simultaneous cover
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a b : Frame α} {u v i l : α}


lemma Frame.ext_eq (hu : u ∈ a.ext) (hv : v ∈ a.ext) (hne : u ≠ v) :
    a.ext = {u,v} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hu,hv⟩
  rw [a.two,Finset.card_pair hne]

lemma Challenge.no_end (h : Challenge O E) (h0 : 1 ≤ excess O E) (ha : a.On O E)
    (hc : credit E a.int = 2) (hb : Scored O E I) (hd : Disjoint a.int I) :
    Disjoint a.ext I := by
  rcases hb.cases with hi|hi
  · exact ha.ends_out hc hi hd
  obtain ⟨b,hb',rfl⟩ := hi.1.frame
  obtain ⟨e,x,he⟩ := hb'.defect hi.2
  apply Finset.disjoint_left.mpr
  intro u hu hbu
  obtain ⟨v,hv,hne⟩ := Frame.another hu
  have hn : v ∉ b.int := fun hv' => hne
    ((he.hit_from ha hd hu hbu).2.trans (he.hit_from ha hd hv hv').2.symm)
  have hi' : Scored O E a.int := ⟨ha.fits,by omega⟩
  have hk := h.double_drop (by omega) hi' hb hd
  have hh := ha.end_high hc h (by omega) hv
  obtain ⟨T,ht,hvt⟩ := h.double_available hi' hb hd (ha.ends hv)
    (fun h => (Finset.mem_union.mp h).elim (Finset.disjoint_left.mp a.disj hv) hn) (by omega)
  have hs : a.ext ⊆ {u} ∪ T := by
    rw [Frame.ext_eq hu hv hne];simp [hvt]
  have hp := (b.pay hbu T).chain (a.plain hs)
  have hp' : Pay (Inc E (a.int ∪ b.int)) T ({u} ∪ ∅) 5 := by
    rw [inc_union,ha.intact hc,he.row,Finset.union_insert,Finset.insert_eq_of_mem
      (Finset.mem_union_left _ (he.hit_from ha hd hu hbu).1),Finset.union_comm]
    exact hp
  have hcost := hp'.cost ht
  omega

namespace Peel
variable (h : Peel O E a B)
include h

lemma ban (ht : Minimum B T) (ha : a.ext ⊆ T) (he : IsTransversal (surplus E B a) T) :
    False := by
  obtain ⟨R,_,hc,hR⟩ := a.two_with_ends
  have hx : IsTransversal E (R ∪ T) := by
    intro e hmem
    by_cases hb : e ∈ B
    · exact enlarge ht.1 Finset.subset_union_right e hb
    by_cases hr : e ∈ a.rows
    · exact enlarge hR (Finset.union_subset_union (Finset.Subset.refl _) ha) e hr
    exact enlarge he Finset.subset_union_right e
      (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hmem,hb⟩,hr⟩)
  have hh := (tau_le hx).trans (Finset.card_union_le ..)
  rw [h.delta,ht.2,hc] at hh
  omega

lemma end_port (hu : u ∈ a.ext) : ∃ e ∈ a.rows, (e,u) ∈ ports E B := by
  obtain ⟨e,he,hue⟩ := mem_verts.mp (a.vext hu)
  exact ⟨e,he,mem_ports.mpr ⟨h.gone he,h.ends hu,hue⟩⟩

lemma other_card (he : e ∈ surplus E B a) :
    2 ≤ (e ∩ verts B).card ∧ (e ∩ verts B).card ≤ 3 := by
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
  have ht : (e ∩ a.int).card ≤ 1 := by
    by_cases hd : Disjoint e a.int
    · simp [Finset.disjoint_iff_inter_eq_empty.mp hd]
    have hm := mem_inc.mpr ⟨(Finset.mem_sdiff.mp he).1,hd⟩
    rcases (show Scored O E a.int from ⟨h.frame.fits,h.live⟩).cases with hu|hu
    · rw [h.frame.intact hu.2] at hm
      exact False.elim (hn hm)
    obtain ⟨f,x,hf⟩ := h.frame.defect hu.2
    rw [hf.row] at hm
    rw [(Finset.mem_insert.mp hm).resolve_right hn,hf.one,Finset.card_singleton]
  have hu := Finset.card_sdiff_add_card_inter e a.int
  have hv : e ∩ verts B = e \ a.int := by
    rw [h.ground]
    ext x
    simp only [Finset.mem_inter,Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,subset_verts (Finset.mem_sdiff.mp he).1 h.1,h.2⟩⟩
  rw [hv]
  rw [h.ordinary_card he] at hu
  omega

lemma other_port (he : e ∈ surplus E B a) (hx : x ∈ e ∩ verts B) :
    (e,x) ∈ ports E B :=
  mem_ports.mpr ⟨(Finset.mem_sdiff.mp he).1,(Finset.mem_inter.mp hx).2,(Finset.mem_inter.mp hx).1⟩

lemma active (he : e ∈ surplus E B a) : (e ∩ verts B).Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (h.other_card he).1)

lemma port_case (hp : (e,x) ∈ ports E B) :
    x ∈ a.ext ∨ (e ∈ surplus E B a ∧ x ∈ e ∩ verts B) := by
  obtain ⟨he,hv,hx⟩ := mem_ports.mp hp
  by_cases hh : e ∈ a.rows
  · exact .inl ((Finset.mem_union.mp (Frame.labels hh hx)).resolve_left
      (Finset.disjoint_left.mp h.disjoint hv))
  exact .inr ⟨Finset.mem_sdiff.mpr ⟨he,hh⟩,Finset.mem_inter.mpr ⟨hx,hv⟩⟩

lemma no_one (hen : a.ext = {u,v}) (ht : surplus E B a = {e})
    (hx : x ∈ e ∩ verts B) : ¬ Ask B {u,v,x} := by
  rintro ⟨T,hT,hsub⟩
  apply h.ban hT
  · rw [hen]
    exact Finset.Subset.trans (by simp [Finset.insert_subset_iff]) hsub
  intro g hg
  rw [ht] at hg
  rw [Finset.mem_singleton.mp hg]
  exact ⟨x,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,hsub (by simp)⟩⟩

lemma no_two (hen : a.ext = {u,v}) (ht : surplus E B a = {e,f})
    (hx : x ∈ e ∩ verts B) (hy : y ∈ f ∩ verts B) : ¬ Ask B {u,v,x,y} := by
  rintro ⟨T,hT,hsub⟩
  apply h.ban hT
  · rw [hen]
    exact Finset.Subset.trans (by simp [Finset.insert_subset_iff]) hsub
  intro g hg
  rw [ht] at hg
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl|rfl
  · exact ⟨x,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,hsub (by simp)⟩⟩
  exact ⟨y,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,hsub (by simp)⟩⟩

end Peel

end Liu757

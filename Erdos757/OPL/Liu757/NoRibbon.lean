module

public import OPL.Liu757.OpenArms

@[expose] public section

/-!
# Tightness of the inner fence rules out the circuit-only case
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace OpenArms
variable (h : OpenArms O E Q Z C v x y e f g)
include h


lemma meet (hi : I ∈ del C {v}) : (endsC C ∩ I).card ≤ 1 := by
  have hq : ∀ i ∈ endsC C ∩ I, i = x ∨ i = y := by
    intro i hi'
    obtain ⟨he,hi'⟩ := Finset.mem_inter.mp hi'
    rw [h.order] at he
    have hu := (Finset.mem_insert.mp he).resolve_left (fun hh =>
      Finset.disjoint_singleton_right.mp (mem_del.mp hi).2 (hh ▸ hi'))
    exact (Finset.mem_insert.mp hu).imp_right Finset.mem_singleton.mp
  apply Finset.card_le_one.mpr
  intro i ha j hb
  rcases hq _ ha with rfl|rfl <;> rcases hq _ hb with rfl|rfl
  · rfl
  · exact (h.not_both hi (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2).elim
  · exact (h.not_both hi (Finset.mem_inter.mp hb).2 (Finset.mem_inter.mp ha).2).elim
  · rfl

lemma included : verts (fence C v) ⊆ verts C := by
  intro i hi
  obtain ⟨d,hd,hi⟩ := mem_verts.mp hi
  rcases Finset.mem_insert.mp hd with rfl|hd
  · exact endsC_sub hi
  exact subset_verts (del_subset _ _ hd) hi

lemma modest : Modest (insert (endsC C) O) (fence C v) := by
  have hd := h.xclean h.ve
  refine ⟨hd.adm.add_tip h.three (fun _ hi => h.meet (Finset.mem_inter.mp hi).1) h.ve
    (not_del C v),Finset.insert_subset_insert _ hd.plain,?_⟩
  intro i hi
  have he : Disjoint {endsC C} (del C {v}) := by simp [h.fresh]
  rw [fence,←Finset.singleton_union,deg_union he,deg_single]
  have hh := deg_subset (del_subset C {v}) i
  split
  next hv => have := (mem_endsC.mp hv).2;omega
  have := h.c_bounded (h.included hi)
  omega

lemma tight : (verts (fence C v)).card ≤ (fence C v).card + 2 := by
  have hh := Finset.card_le_card h.included
  have hk : (fence C v).card = (del C {v}).card + 1 := Finset.card_insert_of_notMem h.fresh
  have := h.xrows h.ve
  have := h.exact
  omega

lemma unitF : Piece (fence C v) :=
  ⟨Finset.insert_nonempty ..,h.fenceClean,h.critical,
    Sparse.connected h.modest.inq.gap (by have := h.tight;omega)⟩

lemma cheap_inner : pot O (del C {v}) + 5 ≤ pot (insert (endsC C) O) (fence C v) := by
  have hu : Liu757.bill (insert (endsC C) O) (fence C v) =
      2 + Liu757.bill O (del C {v}) := by
    rw [←bill_unseen O (del C {v}) h.fresh,fence,Liu757.bill,Finset.sum_insert h.fresh]
    simp [fee,h.three,Liu757.bill]
  have hv := Finset.card_le_card h.included
  have hx := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr h.vc)
  rw [Finset.card_singleton,←h.xsupport h.vc] at hx
  have := h.rises
  unfold pot potOn
  omega

lemma impossible : False := by
  have hm : measure (fence C v) < measure E := by
    have hu := Finset.card_le_card (h.included.trans (verts_mono h.sub))
    have hk : (fence C v).card = (del C {v}).card + 1 := Finset.card_insert_of_notMem h.fresh
    have := h.xrows h.ve
    have := h.back_card
    unfold measure
    omega
  have hg := h.ih _ _ hm h.modest.adm h.unitF
  have hb := h.cheap_pair h.left h.right
  have he := h.back_exact h.cheap
  have hf := h.cheap_inner
  have hh := h.modest.tight hg h.tight (by omega)
  have hp : Pendant (fence C v) (endsC C) v :=
    ⟨Finset.mem_insert_self ..,h.ve,fun ht hv =>
      (Finset.mem_insert.mp ht).resolve_right
        (fun hr => Finset.disjoint_singleton_right.mp (mem_del.mp hr).2 hv)⟩
  exact hp.fails (by rw [h.three];decide) hh

end OpenArms

theorem Ribbon.impossible (h : Ribbon O E Q Z C) : False := by
  obtain ⟨v,x,y,e,f,g,hb,hn⟩ := h.branch
  by_cases hf : Can (backRows E C) {f}
  · exact OpenArms.impossible ⟨hb,hf,hn.mp hf⟩
  exact hb.blocked hf (mt hn.mpr hf)

end Liu757

module

public import OPL.Liu757.SprigLabel

@[expose] public section

/-!
# Unmarking saves two units on top of the brush cut
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace Sprig
variable (h : Sprig O E Q Z a e f x y z)
include h

lemma eight : (Inc E a.int).card = 8 := by
  have hd : Disjoint a.rows ({e,f}:Family α) := by
    simp [(Finset.mem_sdiff.mp h.extrow).2,(Finset.mem_sdiff.mp h.flip.extrow).2]
  rw [h.account,Finset.card_union_of_disjoint hd,a.six,Finset.card_pair h.ene]

lemma positions : (pos E a.int).card = 18 := by
  have hh := pos_diff h.ha.sub a.int
  rw [a.sixteen,h.both,Finset.card_pair
    (show (e,x) ≠ (f,y) from fun hh => h.ene (congrArg Prod.fst hh))] at hh
  exact hh.symm


lemma arm_prem : prem Q e = prem O e := by
  have hn : e ≠ Z := fun hh => (Finset.mem_sdiff.mp h.extrow).2 (hh ▸ h.used)
  simp [prem,fee,h.risk.turn,hn]

lemma arms_rate : toll O {e,f} a.int ≤ 2 + (bonus Q (Inc E a.int) : ℤ) := by
  have he : Z ≠ e := fun hh => (Finset.mem_sdiff.mp h.extrow).2 (hh ▸ h.used)
  have hf : Z ≠ f := fun hh => (Finset.mem_sdiff.mp h.flip.extrow).2 (hh ▸ h.used)
  have hz : Z ∈ Inc E a.int := by rw [h.account]; exact Finset.mem_union_left _ h.used
  have hb := bonus_mono Q (show ({Z,e,f}:Family α) ⊆ Inc E a.int from
    Finset.insert_subset hz (Finset.insert_subset h.ei (Finset.singleton_subset_iff.mpr h.flip.ei)))
  have hp : prem Q Z = 2 := by simp [prem,fee,h.risk.red,h.risk.triple]
  rw [show bonus Q {Z,e,f} = 2 + (prem O e + prem O f) from by
    rw [bonus,Finset.sum_insert (by simp [he,hf]),Finset.sum_pair h.ene,hp,h.arm_prem,
      h.swap.arm_prem]] at hb
  have := (h.front.sizes h.risk.toChallenge).1
  have := (h.flip.front.sizes h.risk.toChallenge).1
  rw [toll_two O _ h.ene]
  unfold prem at hb
  omega

lemma old_cost (hr : Reduces (brush E a e f x y z) P) :
    4 * ((verts E).card : ℤ) - 4 * (verts (total P)).card + 2 * pot Q E - 10 +
      (missingRows E a.int P).card + bonus Q (Inc E a.int) ≤
      (∑ D ∈ P, residual E O a.int D) + toll O (newRows E a.int P) a.int := by
  have hq := h.amend.full_ledger hr (Layout.empty Q E) h.risk.admiss (by simp [verts])
  rw [h.eight,h.positions,h.size,h.tau,score,Finset.sum_empty,excess,h.risk.zero] at hq
  omega

lemma area (hr : Reduces (brush E a e f x y z) P) :
    verts (total P) ∩ a.int ⊆ {z,x,y} := by
  intro v hv
  obtain ⟨hv,hi⟩ := Finset.mem_inter.mp hv
  obtain ⟨g,hg,hvg⟩ := mem_verts.mp hv
  exact h.boundary (hr.sub hg) hvg hi

lemma inside_gap (hr : Reduces (brush E a e f x y z) P) :
    (verts (total P)).card + 7 ≤ (verts E).card + (verts (total P) ∩ a.int).card := by
  have hs := Finset.card_le_card
    (Finset.union_subset (verts_mono (hr.sub.trans h.sub)) h.ha.inside)
  have hh := Finset.card_union_add_card_inter (verts (total P)) a.int
  rw [a.seven] at hh
  omega

lemma area_gap (hr : Reduces (brush E a e f x y z) P) :
    (verts (total P)).card + 4 ≤ (verts E).card := by
  have hh := Finset.card_le_card (h.area hr)
  rw [a.row_size h.bar] at hh
  have := h.inside_gap hr
  omega

lemma paid_gap (hr : Reduces (brush E a e f x y z) P)
    (hn : {z,x,y} ∉ total P) : (verts (total P)).card + 5 ≤ (verts E).card := by
  have hh : verts (total P) ∩ a.int ⊆ {x,y} := by
    intro v hv
    apply (Finset.mem_insert.mp (h.area hr hv)).resolve_left
    rintro rfl
    obtain ⟨g,hg,hvg⟩ := mem_verts.mp (Finset.mem_inter.mp hv).1
    exact hn (h.cap_leaf (hr.sub hg) hvg ▸ hg)
  have hc := Finset.card_le_card hh
  rw [Finset.card_pair h.xne] at hc
  have := h.inside_gap hr
  omega

lemma new_sub (hr : Reduces (brush E a e f x y z) P) :
    newRows E a.int P ⊆ {{z,x,y},e,f} :=
  fun _ hg => (Finset.mem_union.mp (hr.sub (Finset.mem_sdiff.mp hg).1)).resolve_left
    (Finset.mem_sdiff.mp hg).2

lemma new_arms (hr : Reduces (brush E a e f x y z) P) :
    {e,f} ⊆ newRows E a.int P := by
  apply Finset.insert_subset
  · exact Finset.mem_sdiff.mpr ⟨h.keep hr,h.arm_out⟩
  exact Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr
    ⟨h.keeps hr (by simp),h.swap.arm_out⟩)

lemma no_bar (hr : Reduces (brush E a e f x y z) P)
    (hn : {z,x,y} ∉ total P) :
    newRows E a.int P = {e,f} := by
  apply Finset.Subset.antisymm _ (h.new_arms hr)
  intro g hg
  exact (Finset.mem_insert.mp (h.new_sub hr hg)).resolve_left
    (fun hh => hn (hh ▸ (Finset.mem_sdiff.mp hg).1))

lemma has_bar (hr : Reduces (brush E a e f x y z) P)
    (hn : {z,x,y} ∈ total P) :
    newRows E a.int P = {{z,x,y},e,f} :=
  Finset.Subset.antisymm (h.new_sub hr)
    (Finset.insert_subset (Finset.mem_sdiff.mpr ⟨hn,h.outside⟩) (h.new_arms hr))

lemma toll_bar (hr : Reduces (brush E a e f x y z) P)
    (hn : {z,x,y} ∈ total P) :
    toll O (newRows E a.int P) a.int ≤ 6 + (bonus Q (Inc E a.int) : ℤ) := by
  have hd : Disjoint ({{z,x,y}}:Family α) {e,f} := by simp [h.beam,h.beam']
  have hfee : fee O {z,x,y} = 2 := by simp [fee,a.row_size h.bar,(Finset.mem_inter.mp (h.ha h.bar)).2]
  rw [h.has_bar hr hn,←Finset.singleton_union,toll_add O _ hd,toll_single,hfee,
    Finset.sdiff_eq_empty_iff_subset.mpr h.shelf,Finset.card_empty]
  have := h.arms_rate
  omega

lemma off_sub (hr : Reduces (brush E a e f x y z) P) :
    off E a.int P ⊆ a.rows \ a.mid := by
  intro g hg
  obtain ⟨hi,hh⟩ := mem_off.mp hg
  have hu : g ∉ newRows E a.int P := fun hk => hh
    ((hr.toPacking.new_disj E a.int).symm.mono_left (subset_verts hk))
  have hs : g ∈ a.rows :=
    (Finset.mem_union.mp (h.account ▸ hi : g ∈ a.rows ∪ {e,f})).resolve_right
      (fun hv => hu (h.new_arms hr hv))
  exact Finset.mem_sdiff.mpr ⟨hs,fun hg =>
    hh ((native_disj E a.int P).symm.mono_left (Frame.mid_in hg))⟩

lemma off_size (hr : Reduces (brush E a e f x y z) P) :
    (off E a.int P).card ≤ 2 :=
  (Finset.card_le_card (h.off_sub hr)).trans_eq a.ledge_size


lemma home (hr : Reduces (brush E a e f x y z) P)
    (hn : (native E a.int P).Nonempty) :
    (∑ B ∈ native E a.int P, residual E O a.int B) ≤ (missingRows E a.int P).card := by
  have hh := h.amend.home h.risk.toChallenge hr
    (pin_delete h.ha.inside (Finset.card_pos.mp (by rw [a.seven];decide))) hn
  have := h.off_size hr
  have := Finset.card_pos.mpr hn
  omega

end Sprig
end Liu757

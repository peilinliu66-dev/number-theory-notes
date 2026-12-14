module

public import OPL.Liu757.KnotCuts

@[expose] public section

/-!
# Replacing the leftover incident row by a marked triple
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a b : Frame α} {u v i l : α}


def pendant (B : Family α) (e : Finset α) (l : α) : Finset α := insert l (e ∩ verts B)

def tether (E : Family α) (a b : Frame α) (i : α) (B : Family α) (e : Finset α) (l : α) :
    Family α := del E (socket a b i) ∪ {pendant B e l}

namespace Knot
variable (h : Knot O E a B b e i l)
include h

lemma cost : (Inc E (socket a b i)).card = 13 + deg (del B b.int) i := by
  have ha := Finset.card_sdiff_add_card_eq_card h.proper.1
  rw [h.toPeel.counts,h.left,Finset.card_singleton] at ha
  have hb := Finset.card_sdiff_add_card_eq_card (del_subset B b.int)
  rw [inc_del,h.onB.intact h.fixed,b.six] at hb
  have hi := Finset.card_sdiff_add_card_eq_card (del_subset (del B b.int) {i})
  rw [inc_del,inc_singleton] at hi
  have he := Finset.card_sdiff_add_card_eq_card (del_subset E (socket a b i))
  rw [inc_del] at he
  rw [←h.cut_eq] at hi
  omega

lemma trio : (pendant B e l).card = 3 := by
  have hh := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp h.pierce)
  have hh' : e ∩ verts B = e \ a.int := by
    rw [h.toPeel.ground]
    ext x
    simp only [Finset.mem_inter,Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun hx => ⟨hx.1,
      subset_verts (Finset.mem_sdiff.mp h.old).1 hx.1,hx.2⟩⟩
  have hne : l ∉ e := Finset.disjoint_right.mp h.end_disjoint h.outer
  have hk : l ∉ e ∩ verts B := fun hx => hne (Finset.mem_inter.mp hx).1
  rw [pendant,Finset.card_insert_of_notMem hk]
  have := Finset.card_sdiff_add_card_inter e a.int
  have hk' := (h.toPeel.other_card h.leftover).1
  rw [hh'] at hk' ⊢
  have := h.sz
  omega

lemma pend_out : pendant B e l ⊆ verts E \ socket a b i := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact Finset.mem_sdiff.mpr ⟨verts_mono h.proper.1 (h.onB.ends h.outer),h.out⟩
  obtain ⟨he,hb⟩ := Finset.mem_inter.mp hx
  refine Finset.mem_sdiff.mpr ⟨verts_mono h.proper.1 hb,fun hd => ?_⟩
  rcases Finset.mem_union.mp hd with hv|hv
  · exact (Finset.mem_union.mp hv).elim (Finset.disjoint_left.mp h.disjoint hb)
      (Finset.disjoint_left.mp h.is_disjoint he)
  exact Finset.disjoint_left.mp h.end_disjoint he ((Finset.mem_singleton.mp hv).symm ▸ h.inner)

lemma pend_thin : pendant B e l ⊆ insert l e :=
  Finset.insert_subset_insert l Finset.inter_subset_left

lemma gap : τ (del B b.int) ≤ τ (tether E a b i B e l) := by
  rw [tether,h.cut_eq,Finset.union_singleton]
  exact h.address (Finset.insert_nonempty ..) h.pend_thin

lemma fresh : pendant B e l ∉ del E (socket a b i) := by
  intro hold
  have hk := h.gap
  rw [tether,Finset.union_singleton,Finset.insert_eq_of_mem hold,h.cut_eq] at hk
  have := h.step
  omega

lemma pend_needed (hr : Reduces (tether E a b i B e l) P) :
    pendant B e l ∈ total P := by
  by_contra hn
  have hs : total P ⊆ del E (socket a b i) := by
    intro f hf
    rcases Finset.mem_union.mp (hr.sub hf) with hh|hh
    · exact hh
    exact False.elim (hn ((Finset.mem_singleton.mp hh) ▸ hf))
  have hk := (h.ch.piece.clean.mono (del_subset ..)).tau_mono hs
  rw [hr.same,h.cut_eq] at hk
  have := h.step
  have := h.gap
  omega

lemma pend_new (hr : Reduces (tether E a b i B e l) P) :
    newRows E (socket a b i) P = {pendant B e l} :=
  hr.new_eq rfl (Finset.disjoint_singleton_left.mpr h.fresh)
    (Finset.singleton_subset_iff.mpr (h.pend_needed hr))

lemma whole : verts (tether E a b i B e l) ⊆ verts E \ socket a b i := by
  rw [tether,verts_union]
  apply Finset.union_subset
  · exact fun _ hx => Finset.mem_sdiff.mpr ⟨verts_mono (del_subset ..) hx,
      Finset.disjoint_left.mp (verts_del_disjoint ..) hx⟩
  simpa [verts] using h.pend_out

lemma fund : deg {pendant B e l} x ≤ deg (E \ del B b.int) x := by
  rw [deg_single]
  split
  · rename_i hx
    apply deg_pos
    rcases Finset.mem_insert.mp hx with rfl|hx
    · have hs : b.rows ⊆ E \ del B b.int :=
        fun _ hf => Finset.mem_sdiff.mpr ⟨h.proper.1 (h.onB.sub hf),
          fun hh => b.touch hf (mem_del.mp hh).2⟩
      exact verts_mono hs (b.vext h.outer)
    exact subset_verts (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h.old).1,fun hh =>
      (Finset.mem_sdiff.mp h.old).2 (del_subset _ _ hh)⟩) (Finset.mem_inter.mp hx).1
  exact Nat.zero_le _

lemma amend : Amend O E (patchLabel O E (socket a b i) e)
    (tether E a b i B e l) (socket a b i) := by
  refine h.ch.admiss.patch (Finset.mem_sdiff.mp h.old).1 ?_ ?_
    (Finset.disjoint_singleton_left.mpr h.fresh) ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_singleton.mp hg]
    exact Finset.insert_nonempty ..
  · intro g hg
    rw [Finset.mem_singleton.mp hg,h.trio]
  · rw [Finset.card_singleton,h.cost];omega
  · exact Finset.card_le_card (h.whole.trans Finset.sdiff_subset)
  intro x _
  apply h.fund.trans
  rw [←inc_del,h.cut_eq]
  exact deg_subset (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (del_subset ..)) _

lemma rate : toll (patchLabel O E (socket a b i) e) {pendant B e l} (socket a b i) ≤ 3 := by
  have hd : Disjoint (pendant B e l) (socket a b i) :=
    Finset.sdiff_disjoint.mono_left h.pend_out
  rw [toll_single,Finset.sdiff_eq_self_of_disjoint hd,h.trio]
  unfold fee
  rw [h.trio]
  split_ifs <;> norm_num <;> omega

end Knot

end Liu757

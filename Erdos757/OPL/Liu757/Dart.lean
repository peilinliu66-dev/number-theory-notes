module

public import OPL.Liu757.OneSlack

@[expose] public section

/-!
# The marked triple obtained after deleting the leaf centre
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


structure Dart (O E : Family α) (e : Finset α) (x y z : α) (f g T : Finset α) : Prop
    extends Braces O E e x y z f g where
  sub : T ⊆ sleeve f g y z
  triple : T.card = 3

namespace Dart
variable (h : Dart O E e x y z f g T)
include h

lemma ne : T.Nonempty := Finset.card_pos.mp (by rw [h.triple];decide)
lemma fresh : T ∉ del E e := fun ht => h.not_inside ht h.sub
lemma alt : Disjoint (del E e) {T} := Finset.disjoint_singleton_right.mpr h.fresh
lemma red : T ∉ O ∩ del E e := fun ht => h.fresh (Finset.mem_inter.mp ht).2
lemma supp : T ⊆ verts (del E e) := h.sub.trans h.kept
lemma vtx : verts (del E e ∪ {T}) = verts (del E e) := by
  rw [verts_union]
  simpa [verts] using (Finset.union_eq_left.mpr h.supp)
lemma space : Disjoint (verts (del E e ∪ {T})) e := by
  rw [h.vtx];exact verts_del_disjoint ..

lemma admiss : Admiss (O ∩ del E e) (del E e ∪ {T}) := by
  refine ⟨?_,?_,h.fail.admiss.ordinary.mono ?_⟩
  · intro I hi
    rcases Finset.mem_union.mp hi with he|he
    · exact h.clean _ he
    rw [Finset.mem_singleton.mp he];exact h.ne
  · intro I hi
    rcases Finset.mem_union.mp hi with he|he
    · exact h.fail.admiss.size _ (del_subset E e he)
    rw [Finset.mem_singleton.mp he,h.triple]
  intro I hi
  obtain ⟨ho,he⟩ := Finset.mem_inter.mp (Finset.mem_inter.mp hi).2
  exact Finset.mem_inter.mpr ⟨del_subset E e he,ho⟩

lemma plus : τ (del E e ∪ {T}) = τ (del E e) + 1 := by
  apply le_antisymm
  · rw [Finset.union_comm,Finset.singleton_union]
    exact tau_ins h.ne h.clean
  by_contra! hn
  obtain ⟨R,hr⟩ := h.admiss.clean.opt
  obtain ⟨u,hu⟩ := hr.1 T (by simp)
  obtain ⟨hu,hr'⟩ := Finset.mem_inter.mp hu
  exact h.unpaid (h.sub hu) ⟨_,optimal (hr.1.mono Finset.subset_union_left)
    (hr.2.trans_le (by omega)),hr'⟩

lemma price : pot (O ∩ del E e) (del E e ∪ {T}) = 2 := by
  have hb : bill (O ∩ del E e) (del E e) = bill O (del E e) :=
    bill_agree (by intro I hi;simp [hi])
  have ht : bill (O ∩ del E e) {T} = 3 := by simp [bill,fee_mark h.triple h.red]
  have hc := h.cost
  unfold pot potOn at *
  rw [bill_add _ h.alt,hb,ht,h.vtx,h.plus]
  omega

lemma debit (u : α) : deg {T} u ≤ deg (Inc E e) u := by
  rw [deg_single]
  split_ifs with hu
  · apply deg_pos
    rcases h.hit (h.sub hu) with hh|hh
    · exact subset_verts (show f ∈ Inc E e by rw [h.inc];simp) hh
    exact subset_verts (show g ∈ Inc E e by rw [h.inc];simp) hh
  exact Nat.zero_le _

lemma amendment : Amend O E (O ∩ del E e) (del E e ∪ {T}) e := by
  refine ⟨h.admiss,?_,fun I hi => by simp [hi],?_,?_⟩
  · have hc := inc_card_add_del E e
    rw [h.inc,Finset.card_eq_three.mpr
      ⟨e,f,g,h.left.apart.symm,h.right.apart.symm,h.fg,rfl⟩] at hc
    rw [measure,measure,h.vtx,Finset.card_union_of_disjoint h.alt,Finset.card_singleton]
    have := Finset.card_le_card (verts_mono (del_subset E e))
    omega
  · intro I hi
    refine ⟨hi.mono ?_,h.space.mono_left hi.sub⟩
    intro W hw
    obtain ⟨ho,he⟩ := Finset.mem_inter.mp (Finset.mem_inter.mp hw).2
    exact Finset.mem_inter.mpr ⟨del_subset E e he,ho⟩
  intro u _
  rw [deg_union h.alt,deg_del_inc E e u]
  exact Nat.add_le_add_left (h.debit u) _

end Dart
end Liu757

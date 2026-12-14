module

public import OPL.Liu757.Unclasp

@[expose] public section

/-!
# Every new distinguished triple is linear against all old rows
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dart

variable (h : Dart O E e x y z f g T)
include h


lemma independent (hi : I ∈ del E e) : (T ∩ I).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u hu v hv
  by_contra hn
  obtain ⟨ht,hiu⟩ := Finset.mem_inter.mp hu
  obtain ⟨ht',hiv⟩ := Finset.mem_inter.mp hv
  have hh : {u,v} ∉ O ∩ del E e := by
    intro hg
    exact h.not_inside (Finset.mem_inter.mp hg).2
      (Finset.insert_subset (h.sub ht) (Finset.singleton_subset_iff.mpr (h.sub ht')))
  exact Clasp.impossible (show Clasp (O ∩ del E e) (del E e ∪ {T}) T I {u,v} from
    ⟨h.risk,h.strict,by simp,h.red,Finset.mem_union_left _ hi,
      by rintro rfl;exact h.fresh hi,h.triple,Finset.card_pair hn,
      Finset.insert_subset ht (Finset.singleton_subset_iff.mpr ht'),
      Finset.insert_subset hiu (Finset.singleton_subset_iff.mpr hiv),hh⟩)

lemma linear : IsL3 ((del E e ∪ {T}) ∩ insert T (O ∩ del E e)) := by
  have hm : ∀ W ∈ ((del E e ∪ {T}) ∩ insert T (O ∩ del E e)), W = T ∨ W ∈ del E e ∩ O := by
    intro W hw
    exact (Finset.mem_insert.mp (Finset.mem_inter.mp hw).2).imp_right (fun h' =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h').2,(Finset.mem_inter.mp h').1⟩)
  have hl := (h.fail.admiss.mono (del_subset E e)).ordinary.l3
  constructor
  · intro I hi
    rcases hm I hi with rfl|hh
    · exact h.triple
    exact hl.card3 _ hh
  intro I hi W hw hne
  rcases hm I hi with rfl|ha <;> rcases hm W hw with rfl|hb
  · contradiction
  · exact h.independent (Finset.mem_inter.mp hb).1
  · rw [Finset.inter_comm]
    exact h.independent (Finset.mem_inter.mp ha).1
  exact hl.linear _ ha _ hb hne

end Dart

lemma Braces.dart (h : Braces O E e x y z f g) : ∃ T, Dart O E e x y z f g T := by
  obtain ⟨T,ht,hh⟩ := Finset.exists_subset_card_eq h.three
  exact ⟨T,h,ht,hh⟩

end Liu757

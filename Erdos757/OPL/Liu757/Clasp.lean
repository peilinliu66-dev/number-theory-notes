module

public import OPL.Liu757.Shoot

@[expose] public section

/-!
# Contracting two overlapping triples to their common pair
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


def clasp (E : Family α) (e f U : Finset α) : Family α := (E \ {e,f}) ∪ {U}

structure Clasp (O E : Family α) (e f U : Finset α) : Prop where
  risk : Risk O E
  sharp : Sharp O E
  mark : e ∈ E
  red : e ∉ O
  old : f ∈ E
  diff : e ≠ f
  top : e.card = 3
  size : U.card = 2
  left : U ⊆ e
  right : U ⊆ f
  ghost : U ∉ O

namespace Clasp
variable (h : Clasp O E e f U)
include h

lemma missing : U ∉ E := by
  intro he
  have := h.risk.piece.no_nesting he h.mark h.left
  have := h.top;have := h.size
  subst U;omega

lemma triple : f.card = 3 := by
  have := h.risk.admiss.size _ h.old
  by_contra! hn
  exact h.missing ((Finset.eq_of_subset_of_card_le h.right (by rw [h.size];omega)).symm ▸ h.old)

lemma apart : Disjoint (E \ {e,f}) {U} :=
  Finset.disjoint_singleton_right.mpr (fun hu => h.missing (Finset.mem_sdiff.mp hu).1)

lemma both : ({e,f}:Family α) ⊆ E :=
  Finset.insert_subset h.mark (Finset.singleton_subset_iff.mpr h.old)
lemma fixed : U ∈ clasp E e f U := by simp [clasp]
lemma tail (hi : I ∈ clasp E e f U) (hn : I ≠ U) : I ∈ E \ {e,f} :=
  (Finset.mem_union.mp hi).resolve_right (fun hh => hn (Finset.mem_singleton.mp hh))
lemma regular : clasp E e f U ∩ O ⊆ E ∩ O := by
  intro I hi
  obtain ⟨hi,ho⟩ := Finset.mem_inter.mp hi
  exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (h.tail hi (by rintro rfl;exact h.ghost ho))).1,ho⟩

lemma room : verts (clasp E e f U) ⊆ verts E := by
  intro v hv
  obtain ⟨I,hi,hv⟩ := mem_verts.mp hv
  rcases Finset.mem_union.mp hi with hi|hi
  · exact subset_verts (Finset.mem_sdiff.mp hi).1 hv
  rw [Finset.mem_singleton.mp hi] at hv
  exact subset_verts h.mark (h.left hv)

lemma admiss : Admiss O (clasp E e f U) := by
  refine ⟨?_,?_,h.risk.admiss.ordinary.mono h.regular⟩
  · intro I hi
    by_cases hn : I = U
    · subst I;exact Finset.card_pos.mp (by rw [h.size];decide)
    exact h.risk.piece.clean _ (Finset.mem_sdiff.mp (h.tail hi hn)).1
  intro I hi
  by_cases hn : I = U
  · subst I;rw [h.size];decide
  exact h.risk.admiss.size _ (Finset.mem_sdiff.mp (h.tail hi hn)).1

lemma smaller : measure (clasp E e f U) < measure E := by
  have hc := Finset.card_sdiff_add_card_eq_card h.both
  rw [Finset.card_pair h.diff] at hc
  have hn := Finset.card_le_card h.room
  have hm : (clasp E e f U).card = (E \ {e,f}).card + 1 := by
    rw [clasp,Finset.card_union_of_disjoint h.apart,Finset.card_singleton]
  unfold measure
  omega

lemma tau : τ E ≤ τ (clasp E e f U) := by
  obtain ⟨T,ht⟩ := h.admiss.clean.opt
  obtain ⟨u,hu⟩ := ht.1 U h.fixed
  obtain ⟨hu,hut⟩ := Finset.mem_inter.mp hu
  rw [←ht.2]
  apply tau_le
  intro I hi
  by_cases hn : I ∈ ({e,f}:Family α)
  · rcases Finset.mem_insert.mp hn with rfl|hh
    · exact ⟨_,Finset.mem_inter.mpr ⟨h.left hu,hut⟩⟩
    rw [Finset.mem_singleton.mp hh]
    exact ⟨_,Finset.mem_inter.mpr ⟨h.right hu,hut⟩⟩
  exact ht.1 _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hn⟩))

lemma need (hp : Reduces (clasp E e f U) P) : U ∈ total P := by
  apply hp.need h.admiss.clean
  apply lt_of_lt_of_le _ h.tau
  apply lt_of_le_of_lt _ (h.risk.piece.crit _ h.mark)
  apply (h.risk.piece.clean.mono (Finset.erase_subset ..)).tau_mono
  intro I hi
  obtain ⟨hn,hi⟩ := Finset.mem_erase.mp hi
  obtain ⟨hi,he⟩ := Finset.mem_sdiff.mp (h.tail hi hn)
  exact Finset.mem_erase.mpr ⟨fun h' => he (by simp [h']),hi⟩

end Clasp
end Liu757

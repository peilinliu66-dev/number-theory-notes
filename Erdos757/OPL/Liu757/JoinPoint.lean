module

public import OPL.Liu757.AttachRows

@[expose] public section

/-!
# A common fresh point on the two new rows
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Feud
variable (h : Feud O E Q Z A B)
include h


lemma bigger : A.card < (A ∪ B).card := by
  by_contra! hn
  have he := Finset.eq_of_subset_of_card_le Finset.subset_union_left hn
  apply h.ne.symm (h.left.no_nesting h.right ?_)
  exact he.symm ▸ (show B ⊆ A ∪ B from Finset.subset_union_right)

lemma adds (d : ℕ) (hc : (A ∪ B).card = A.card + d) : (B \ A).card = d := by
  have hh := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at hh
  have := Finset.card_union_add_card_inter A B;omega

lemma one (hc : (A ∪ B).card = A.card + 1) :
    A.card = 6 ∧ ∃ e ∈ B \ A, e ⊆ verts A ∧ A ∪ B = insert e A := by
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp (h.adds 1 hc)
  have hh : e ∈ B \ A := he.symm ▸ (Finset.mem_singleton_self e)
  have hs : e ⊆ verts A := by
    have hv := h.exact
    have := h.left.size
    have ht := Finset.eq_of_subset_of_card_le
      (show verts A ⊆ verts (A ∪ B) from verts_mono Finset.subset_union_left) (by omega)
    rw [ht]
    exact subset_verts (Finset.mem_union_right A (Finset.mem_sdiff.mp hh).1)
  refine ⟨?_,e,hh,hs,?_⟩
  · have ht : A.card ≠ 5 := fun ha =>
      (Finset.mem_sdiff.mp hh).2 (h.left.old_F h.lin ha (h.right.sub (Finset.mem_sdiff.mp hh).1) hs)
    have := h.left.size;omega
  exact Finset.Subset.antisymm (Finset.union_subset (Finset.subset_insert ..) (by
    intro f hf
    by_cases hn : f ∈ A
    · exact Finset.mem_insert_of_mem hn
    have : f ∈ B \ A := Finset.mem_sdiff.mpr ⟨hf,hn⟩
    rw [he] at this
    exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp this))))
    (Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_sdiff.mp hh).1)
      Finset.subset_union_left)

lemma one_more (hc : (A ∪ B).card = A.card + 2) :
    ∃ z ∈ verts B, z ∉ verts A ∧ verts (A ∪ B) = insert z (verts A) := by
  have hs : verts A ⊆ verts (A ∪ B) := verts_mono Finset.subset_union_left
  have hc' := Finset.card_sdiff_of_subset hs
  have := h.left.size
  have := h.exact
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (show (verts (A ∪ B) \ verts A).card = 1 by omega)
  have hm : z ∈ verts (A ∪ B) \ verts A := hz.symm ▸ Finset.mem_singleton_self z
  obtain ⟨hh,hn⟩ := Finset.mem_sdiff.mp hm
  refine ⟨z,?_,hn,(Finset.eq_of_subset_of_card_le (Finset.insert_subset hh hs) ?_).symm⟩
  · rw [verts_union] at hh
    exact (Finset.mem_union.mp hh).resolve_left hn
  rw [Finset.card_insert_of_notMem hn];omega

lemma fresh_degree (hc : (A ∪ B).card = A.card + 2) (hz : z ∈ verts B) (hn : z ∉ verts A) :
    fan B z = B \ A ∧ deg B z = 2 ∧ del (A ∪ B) {z} = A := by
  have hs : fan B z ⊆ B \ A := fun e he =>
    Finset.mem_sdiff.mpr ⟨(mem_fan.mp he).1,fun ha => hn (subset_verts ha (mem_fan.mp he).2)⟩
  have hl := h.right.degree hz
  have hd := h.adds 2 hc
  have hh := Finset.eq_of_subset_of_card_le hs (by rw [fan,inc_singleton,hd];exact hl.1)
  refine ⟨hh,?_,?_⟩
  · rw [←hh,fan,inc_singleton] at hd;exact hd
  refine Finset.Subset.antisymm ?_ ?_
  · intro e he
    obtain ⟨he,hd⟩ := mem_del.mp he
    by_contra ha
    have hf : e ∈ B \ A := Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp he).resolve_left ha,ha⟩
    rw [←hh] at hf
    exact Finset.disjoint_singleton_right.mp hd (mem_fan.mp hf).2
  exact fun e he => mem_del.mpr ⟨Finset.mem_union_left _ he,
    Finset.disjoint_singleton_right.mpr fun ht => hn (subset_verts he ht)⟩

lemma extend_names (hc : (A ∪ B).card = A.card + 2) :
    ∃ z e f, z ∉ verts A ∧ e ∈ B \ A ∧ f ∈ B \ A ∧ z ∈ e ∧ z ∈ f ∧
    e.erase z ⊆ verts A ∧ f.erase z ⊆ verts A ∧ Disjoint (e.erase z) (f.erase z) ∧
    A ∪ B = insert e (insert f A) := by
  obtain ⟨z,hz,hn,hh⟩ := h.one_more hc
  obtain ⟨he,_,_⟩ := h.fresh_degree hc hz hn
  obtain ⟨e,f,hne,heq⟩ := Finset.card_eq_two.mp (h.adds 2 hc)
  have hv : ∀ i ∈ B \ A, z ∈ i ∧ i.erase z ⊆ verts A := by
    intro i hi
    have hs := subset_verts (Finset.mem_union_right A (Finset.mem_sdiff.mp hi).1)
    rw [hh] at hs
    refine ⟨(mem_fan.mp (he.symm ▸ hi : i ∈ fan B z)).2,?_⟩
    intro x hx
    obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
    exact (Finset.mem_insert.mp (hs hx)).resolve_left hne
  have hei : e ∈ B \ A := by rw [heq];simp
  have hfi : f ∈ B \ A := by rw [heq];simp
  obtain ⟨he',hes⟩ := hv _ hei
  obtain ⟨hf',hfs⟩ := hv _ hfi
  refine ⟨z,e,f,hn,hei,hfi,he',hf',hes,hfs,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hn,hx⟩ := Finset.mem_erase.mp hx
    exact hne (linear_eq h.lin (h.right.sub (Finset.mem_sdiff.mp hei).1)
      (h.right.sub (Finset.mem_sdiff.mp hfi).1) hx (Finset.mem_erase.mp hy).2 he' hf' hn)
  have eq : A ∪ B = (B \ A) ∪ A := by
    ext g;simp only [Finset.mem_union,Finset.mem_sdiff];tauto
  rw [eq,heq]
  ext;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto

end Feud
end Liu757

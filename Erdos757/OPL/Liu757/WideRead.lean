module

public import OPL.Liu757.Wide

@[expose] public section

/-!
# Reading cubic link contacts back from an embedded frame
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}

open Block

lemma Frame.plainOrSide {i : Fin 9} {R : Finset (Fin 9)} (hu : i ∈ ends)
    (hr : R ∈ Block.plain b.t ∪ Block.side b.t i) :
    (R.image b.g).card = 3 ∧ IsTransversal b.rows (insert (b.g i) (R.image b.g)) := by
  rw [Finset.card_image_of_injective _ b.inj]
  rcases Finset.mem_union.mp hr with h|h
  · obtain ⟨hc,_,hh⟩ := plain_valid _ _ h
    exact ⟨hc,enlarge (b.push hh) (Finset.subset_insert ..)⟩
  obtain ⟨hc,_,hh⟩ := side_valid _ _ hu _ h
  exact ⟨hc,by simpa using b.push hh⟩

lemma Frame.hit {U : Finset (Fin 9)} (h : (U ∩ b.read e).Nonempty)
    (hs : U.image b.g ⊆ T) : (e ∩ T).Nonempty := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨hu,he⟩ := Finset.mem_inter.mp hi
  exact ⟨b.g i,Finset.mem_inter.mpr
    ⟨(Finset.mem_filter.mp he).2,hs (Finset.mem_image_of_mem _ hu)⟩⟩

lemma trans3 (hs : F = {e,f,g}) (he : (e ∩ T).Nonempty)
    (hf : (f ∩ T).Nonempty) (hg : (g ∩ T).Nonempty) : IsTransversal F T := by
  subst F
  intro l hl
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl|rfl <;> assumption

namespace Wide

variable (h : Wide O E B F b v)
include h


lemma read_disj (he : e ∈ F) (hf : f ∈ F) (hne : e ≠ f) :
    Disjoint (b.read e) (b.read f) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hh := h.unique he hf hne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  exact h.away (hh ▸ (Finset.mem_image_of_mem b.g (Finset.mem_filter.mp hi).1 : b.g i ∈ b.int))

lemma read_ok (he : e ∈ F) {i j : Fin 9} (hi : i ∈ b.read e) (hj : j ∈ b.read e) (hne : i ≠ j)
    {r : Finset (Fin 9)} (hr : r ∈ base b.t) (hir : i ∈ r) : j ∉ r := by
  intro hjr
  have hs : r.image b.g ∈ B ∩ O := h.on (Finset.mem_image_of_mem _ hr)
  have hn : e ≠ r.image b.g :=
    fun hh => (Finset.mem_sdiff.mp (h.out ▸ he : e ∈ E \ B)).2
      (hh.symm ▸ (Finset.mem_inter.mp hs).1)
  have hp := h.lin.linear _ (h.member he) _ ((Finset.inter_subset_inter h.sub.1
    (Finset.Subset.refl O)) hs) hn
  have hh := Finset.card_le_card (show ({b.g i,b.g j} : Finset α) ⊆ e ∩ r.image b.g from
    Finset.insert_subset (Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp hi).2,Finset.mem_image_of_mem _ hir⟩) (Finset.singleton_subset_iff.mpr
        (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj).2,Finset.mem_image_of_mem _ hjr⟩)))
  rw [Finset.card_pair (b.inj.ne hne)] at hh
  omega

lemma plain_fail (hs : F = {e,f,g}) (he : e ∈ F) (hh : (b.read e).card = 1)
    {U : Finset (Fin 9)} (hu : U ∈ Block.plain b.t)
    (hf : (U ∩ b.read f).Nonempty) (hg : (U ∩ b.read g).Nonempty) : False := by
  obtain ⟨x,hx,hx',hn⟩ := h.occupy he hh.le
  obtain ⟨T,hT,ht⟩ := h.ready hx' hn
  obtain ⟨hc,_,hc'⟩ := plain_valid _ _ hu
  exact h.no_extension hT (enlarge (b.push hc') Finset.subset_union_left)
    (trans3 hs ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_union_right _ ht⟩⟩
      (Frame.hit hf Finset.subset_union_left) (Frame.hit hg Finset.subset_union_left))
    (by rw [Finset.card_image_of_injective _ b.inj,hc])

lemma side_fail (hs : F = {e,f,g}) {i : Fin 9} (hi : i ∈ ends)
    {U : Finset (Fin 9)} (hu : U ∈ Block.plain b.t ∪ Block.side b.t i)
    (he : (U ∩ b.read e).Nonempty)
    (hf : (U ∩ b.read f).Nonempty) (hg : (U ∩ b.read g).Nonempty) : False := by
  obtain ⟨T,hT,ht⟩ := h.avail (Finset.mem_image_of_mem b.g hi)
  obtain ⟨hc,hm⟩ := Frame.plainOrSide (b:=b) hi hu
  exact h.no_extension hT (enlarge hm (Finset.insert_subset (Finset.mem_union_right _ ht)
    Finset.subset_union_left))
    (trans3 hs (Frame.hit he Finset.subset_union_left)
      (Frame.hit hf Finset.subset_union_left) (Frame.hit hg Finset.subset_union_left)) hc.le

end Wide
end Liu757

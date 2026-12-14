module

public import OPL.Liu757.Glow

@[expose] public section

/-!
# The forced two extra positions after unmarking
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}

structure Fold (O E Q : Family α) (Z : Finset α) (a : Frame α) (e f : Finset α) (x y : α) : Prop where
  risk : Glow O E Q Z
  ha : a.On O E
  used : Z ∈ a.rows
  both : pos (E \ a.rows) a.int = {(e,x),(f,y)}
  ep : (e,x) ∈ pos (E \ a.rows) a.int
  fp : (f,y) ∈ pos (E \ a.rows) a.int

lemma Glow.cross (h : Glow O E Q Z) (ha : a.On O E) (hc : (pos E a.int).card ≤ 18) :
    ∃ e f x y, Fold O E Q Z a e f x y := by
  have hk := pos_diff ha.sub a.int
  rw [a.sixteen] at hk
  have hm := h.in_rows ha hc
  have := h.deep ha hm
  obtain ⟨⟨e,x⟩,⟨f,y⟩,_,hp⟩ := Finset.card_eq_two.mp
    (show (pos (E \ a.rows) a.int).card = 2 by omega)
  exact ⟨e,f,x,y,h,ha,hm,hp,by simp [hp],by simp [hp]⟩

namespace Fold

variable (h : Fold O E Q Z a e f x y)
include h

lemma flip : Fold O E Q Z a f e y x :=
  ⟨h.risk,h.ha,h.used,h.both.trans (Finset.pair_comm ..),h.fp,h.ep⟩

lemma extrow : e ∈ E \ a.rows := (mem_pos.mp h.ep).1
lemma xi : x ∈ a.int := (mem_pos.mp h.ep).2.1
lemma xe : x ∈ e := (mem_pos.mp h.ep).2.2
lemma ei : e ∈ Inc E a.int := mem_inc.mpr ⟨(Finset.mem_sdiff.mp h.extrow).1,
  Finset.not_disjoint_iff.mpr ⟨x,h.xe,h.xi⟩⟩

lemma entry (hg : g ∈ Inc E a.int) : g ∈ a.rows ∨ g = e ∨ g = f := by
  by_cases hh : g ∈ a.rows
  · exact .inl hh
  obtain ⟨hg,hg'⟩ := mem_inc.mp hg
  obtain ⟨u,hu,hu'⟩ := Finset.not_disjoint_iff.mp hg'
  have hp : (g,u) ∈ pos (E \ a.rows) a.int :=
    mem_pos.mpr ⟨Finset.mem_sdiff.mpr ⟨hg,hh⟩,hu',hu⟩
  rw [h.both] at hp
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hp
  exact .inr (hp.imp And.left And.left)

lemma account : Inc E a.int = a.rows ∪ {e,f} := by
  apply Finset.Subset.antisymm
  · intro g hg
    simpa only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] using h.entry hg
  exact Finset.union_subset h.ha.contacts
    (Finset.insert_subset h.ei (Finset.singleton_subset_iff.mpr h.flip.ei))

lemma join (ht : IsTransversal a.rows T) (he : (e ∩ T).Nonempty)
    (hf : (f ∩ T).Nonempty) : IsTransversal (Inc E a.int) T := by
  intro g hg
  rcases h.entry hg with hg|rfl|rfl
  · exact ht _ hg
  · exact he
  exact hf

lemma not_fast (hr : Minimum (del E a.int) U) (hc : T.card ≤ 3)
    (ht : IsTransversal a.rows (T ∪ U)) (he : (e ∩ (T ∪ U)).Nonempty)
    (hf : (f ∩ (T ∪ U)).Nonempty) : False := by
  have hp : Pay (Inc E a.int) U ∅ 3 := ⟨T,hc,h.join ht he hf,Finset.empty_subset _⟩
  have := hp.cost hr
  have := h.risk.four h.ha h.used
  omega

lemma never (hr : Minimum (del E a.int) U) : Disjoint f U := by
  obtain ⟨T,_,hc,hx,ht⟩ := a.one h.xi
  by_contra hh
  exact h.not_fast hr hc.le (enlarge ht Finset.subset_union_left)
    ⟨x,Finset.mem_inter.mpr ⟨h.xe,Finset.mem_union_left _ hx⟩⟩
    (Finset.not_disjoint_iff_nonempty_inter.mp (fun hd => hh (hd.mono_right Finset.subset_union_right)))

lemma not_easy : ¬ a.Easy x y := by
  rintro ⟨T,_,hc,ht,hx,hy⟩
  obtain ⟨U,hu⟩ := (h.risk.piece.clean.mono (del_subset E a.int)).opt
  exact h.not_fast hu hc.le (enlarge ht Finset.subset_union_left)
    ⟨x,Finset.mem_inter.mpr ⟨h.xe,Finset.mem_union_left _ hx⟩⟩
    ⟨y,Finset.mem_inter.mpr ⟨h.flip.xe,Finset.mem_union_left _ hy⟩⟩

lemma xne : x ≠ y := by
  intro he
  obtain ⟨T,hs,hc,hx,ht⟩ := a.one h.xi
  exact h.not_easy ⟨T,hs,hc,ht,hx,he ▸ hx⟩

lemma ene : e ≠ f := by
  intro he
  obtain ⟨T,_,hc,hx,ht⟩ := a.one h.xi
  obtain ⟨U,hu⟩ := (h.risk.piece.clean.mono (del_subset E a.int)).opt
  have he' : (e ∩ (T ∪ U)).Nonempty := ⟨x,Finset.mem_inter.mpr ⟨h.xe,Finset.mem_union_left _ hx⟩⟩
  exact h.not_fast hu hc.le (enlarge ht Finset.subset_union_left) he' (he ▸ he')

lemma front : Front E a.int e x := by
  refine ⟨(Finset.mem_sdiff.mp h.extrow).1,Finset.Subset.antisymm ?_
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨h.xe,h.xi⟩))⟩
  intro z hz
  obtain ⟨he,hi⟩ := Finset.mem_inter.mp hz
  have hp : (e,z) ∈ pos (E \ a.rows) a.int := mem_pos.mpr ⟨h.extrow,hi,he⟩
  rw [h.both] at hp
  simpa [h.ene] using hp

lemma tau : τ E = τ (del E a.int) + 4 := by
  obtain ⟨T,_,hc,hx,ht⟩ := a.one h.xi
  obtain ⟨U,hu⟩ := (h.risk.piece.clean.mono (del_subset E a.int)).opt
  have hp : Pay (Inc E a.int) U ∅ 4 := by
    refine ⟨insert y T,(Finset.card_insert_le ..).trans (by omega),h.join
      (enlarge ht ((Finset.subset_insert ..).trans Finset.subset_union_left))
      ⟨x,Finset.mem_inter.mpr ⟨h.xe,Finset.mem_union_left _ (Finset.mem_insert_of_mem hx)⟩⟩
      ⟨y,Finset.mem_inter.mpr ⟨h.flip.xe,Finset.mem_union_left _ (Finset.mem_insert_self ..)⟩⟩,
      Finset.empty_subset _⟩
  exact le_antisymm (hp.cost hu) (h.risk.four h.ha h.used)

end Fold
end Liu757

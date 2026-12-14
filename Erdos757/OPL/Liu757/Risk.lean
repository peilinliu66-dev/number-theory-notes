module

public import OPL.Liu757.Live

@[expose] public section

/-!
# Two additional positions: the deletion cost is four (Peilin Liu, §5)
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a b : Frame α} {u v i l : α}


structure Risk (O E : Family α) : Prop extends Challenge O E where
  zero : L O E = 0
  cost : 2 ≤ pot O E

lemma Challenge.risk (h : Challenge O E) (hn : ¬ Good O E) : Risk O E := by
  have hz : L O E = 0 := Nat.eq_zero_of_not_pos (fun hh => hn (h.live_good hh))
  exact ⟨h,hz,by by_contra! hh;exact hn (Good.small (by omega) hz)⟩

lemma Risk.silent (h : Risk O E) (hi : Fits O E I) : credit E I = 0 :=
  Nat.eq_zero_of_le_zero (hi.le.trans_eq h.zero)

lemma Risk.full (h : Risk O E) (hi : Fits O E I) : 18 ≤ (pos E I).card := by
  have := h.silent hi
  unfold credit at *
  omega

lemma Risk.four (h : Risk O E) (ha : a.On O E) :
    τ (del E a.int) + 4 ≤ τ E := by
  have hs : 6 ≤ (Inc E a.int).card := a.six ▸ Finset.card_le_card ha.contacts
  have hn : a.int.Nonempty := Finset.card_pos.mp (by rw [a.seven];decide)
  have hp := h.toChallenge.pin ha.inside hn ha.fits.singleton
    (by simp [verts]) ha.fits.four hs
  rw [a.seven] at hp
  have := h.cost
  have := h.full ha.fits
  have := h.zero
  unfold excess at hp
  omega

structure Crossing (O E : Family α) (a : Frame α) (e f : Finset α) (x y : α) : Prop where
  risk : Risk O E
  ha : a.On O E
  both : pos (E \ a.rows) a.int = {(e,x),(f,y)}
  ep : (e,x) ∈ pos (E \ a.rows) a.int
  fp : (f,y) ∈ pos (E \ a.rows) a.int

lemma Risk.cross (h : Risk O E) (ha : a.On O E) (hc : (pos E a.int).card ≤ 18) :
    ∃ e f x y, Crossing O E a e f x y := by
  have hk := pos_diff ha.sub a.int
  rw [a.sixteen] at hk
  have := h.full ha.fits
  obtain ⟨⟨e,x⟩,⟨f,y⟩,_,hp⟩ := Finset.card_eq_two.mp
    (show (pos (E \ a.rows) a.int).card = 2 by omega)
  exact ⟨e,f,x,y,h,ha,hp,by simp [hp],by simp [hp]⟩

namespace Crossing

variable (h : Crossing O E a e f x y)
include h

lemma flip : Crossing O E a f e y x :=
  ⟨h.risk,h.ha,h.both.trans (Finset.pair_comm ..),h.fp,h.ep⟩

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
  have := h.risk.four h.ha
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
  exact le_antisymm (hp.cost hu) (h.risk.four h.ha)

lemma blocked : ∃ u ∈ a.ext, ¬ Available (del E a.int) u := by
  obtain ⟨u,hu,T,_,hc,ht,hx,hy⟩ := a.prescribed_pair h.xi h.flip.xi
  refine ⟨u,hu,?_⟩
  rintro ⟨U,hU,hu'⟩
  exact h.not_fast hU hc.le (enlarge ht (Finset.insert_subset
    (Finset.mem_union_right _ hu') Finset.subset_union_left))
    ⟨x,Finset.mem_inter.mpr ⟨h.xe,Finset.mem_union_left _ hx⟩⟩
    ⟨y,Finset.mem_inter.mpr ⟨h.flip.xe,Finset.mem_union_left _ hy⟩⟩

end Crossing

end Liu757

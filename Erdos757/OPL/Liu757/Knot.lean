module

public import OPL.Liu757.Three

@[expose] public section

/-!
# The common-block obstruction and its forbidden set
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a b : Frame α} {u v i l : α}


structure Knot (O E : Family α) (a : Frame α) (B : Family α) (b : Frame α)
    (e : Finset α) (i l : α) : Prop extends Peel O E a B where
  left : surplus E B a = {e}
  onB : b.On O B
  fixed : credit B b.int = 2
  onlist : b.int ∈ layout O B
  internal : a.ext ⊆ b.int
  endsB : b.ext = {i,l}
  diff : i ≠ l
  enable : ∀ T : Finset α, i ∈ T → Pay (Inc B b.int) T a.ext 3

lemma Peel.knot (h : Peel O E a B) (ht : surplus E B a = {e}) :
    ∃ b i l, Knot O E a B b e i l := by
  obtain ⟨I,hi,hI,hsub⟩ := h.shared_ends ht
  obtain ⟨b,hb,rfl⟩ := hI.1.frame
  obtain ⟨u,v,_,hen⟩ := Finset.card_eq_two.mp a.two
  obtain ⟨i,hi',hpay⟩ := hb.pair_pay hI.2 (hsub (show u ∈ a.ext by simp [hen]))
    (hsub (show v ∈ a.ext by simp [hen]))
  obtain ⟨l,hl,hne⟩ := Frame.another hi'
  exact ⟨b,i,l,h,ht,hb,hI.2,hi,hsub,Frame.ext_eq hi' hl hne,hne,hen.symm ▸ hpay⟩

namespace Knot

variable (h : Knot O E a B b e i l)
include h

lemma subch : Challenge O B :=
  h.ch.under (measure_lt h.proper) (h.ch.admiss.mono h.proper.1) h.piece
    (lt_of_lt_of_le (by rw [b.six]; decide : 1 < b.rows.card) (Finset.card_le_card h.onB.sub))

lemma idleB : idle O E B = 0 := (h.toPeel.no_slack h.left).1
lemma excB : excess O B = 1 := (h.toPeel.no_slack h.left).2
lemma bi : Intact O B b.int := ⟨h.onB.fits,h.fixed⟩
lemma liveB : 0 < credit B b.int := h.bi.scored.2
lemma inner : i ∈ b.ext := by simp [h.endsB]
lemma outer : l ∈ b.ext := by simp [h.endsB]
lemma disj : Disjoint a.int b.int := h.disjoint.symm.mono_right h.onB.inside
lemma leftover : e ∈ surplus E B a := by simp [h.left]
lemma old : e ∈ E \ B := (Finset.mem_sdiff.mp h.leftover).1
lemma sz : e.card = 3 := h.ordinary_card h.old
lemma notrow : e ∉ a.rows := (Finset.mem_sdiff.mp h.leftover).2
lemma exterior (hx : x ∈ verts B) (hx' : x ∉ b.int) :
    Available (del B b.int) x :=
  h.subch.available_one h.bi.scored (by rw [h.excB];decide) hx hx'

lemma is_disjoint : Disjoint e b.int := by
  obtain ⟨u,v,huv,hen⟩ := Finset.card_eq_two.mp a.two
  have hu : u ∈ a.ext := by simp [hen]
  have hv : v ∈ a.ext := by simp [hen]
  obtain ⟨r₁,hr,hp⟩ := h.toPeel.end_port hu
  obtain ⟨r₂,hs,hq⟩ := h.toPeel.end_port hv
  exact Finset.disjoint_left.mpr (fun x hx hx' =>
    h.toPeel.port_out h.idleB h.onlist hr hs hp hq huv (h.internal hu)
      (h.internal hv) h.leftover (Finset.mem_inter.mpr ⟨hx,h.onB.inside hx'⟩) hx')

lemma end_disjoint : Disjoint e b.ext := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨I,hi,hxi⟩ := idle_inside h.proper.1 h.idleB (h.toPeel.other_port h.leftover
    (Finset.mem_inter.mpr ⟨hx,h.onB.ends hx'⟩))
  have hn : b.int ≠ I := fun he => Finset.disjoint_left.mp h.is_disjoint hx (he.symm ▸ hxi)
  exact Finset.disjoint_left.mp (h.subch.no_end h.excB.ge h.onB h.fixed
    (chosen_scored hi) ((chosen O B).1.disj h.onlist hi hn)) hx' hxi

lemma deltaB : τ B = τ (del B b.int) + 3 := h.onB.drop h.liveB h.piece

lemma through (ht : Minimum (del B b.int) T) (hi : i ∈ T) :
    Disjoint T (insert l e) := by
  apply Finset.disjoint_left.mpr
  intro x hx he
  rcases Finset.mem_insert.mp he with rfl|he
  · have hk := h.onB.short_pay h.fixed (show b.ext ⊆ T by simp [h.endsB,Finset.insert_subset_iff,hi,hx])
    have := hk.cost ht
    have := h.deltaB
    omega
  obtain ⟨S,hS,hs⟩ := ((h.enable T hi).mono (Finset.Subset.refl _)
    (show insert x a.ext ⊆ a.ext ∪ T from
      Finset.insert_subset (Finset.mem_union_right _ hx) Finset.subset_union_left)).finish ht h.deltaB
  apply h.toPeel.ban hS (Finset.Subset.trans (Finset.subset_insert ..) hs)
  intro f hf
  rw [h.left] at hf
  rw [Finset.mem_singleton.mp hf]
  exact ⟨x,Finset.mem_inter.mpr ⟨he,hs (by simp)⟩⟩

lemma liveG : Available (del B b.int) i :=
  h.exterior (h.onB.ends h.inner) (Finset.disjoint_left.mp b.disj h.inner)

lemma step : τ (del (del B b.int) {i}) + 1 = τ (del B b.int) :=
  h.liveG.drop (h.piece.clean.mono (del_subset ..))

lemma silent (ht : Minimum (del (del B b.int) {i}) T) :
    Disjoint T (insert l e) := by
  have hc : IsTransversal (del B b.int) (insert i T) := by
    intro f hf
    by_cases hh : i ∈ f
    · exact ⟨i,Finset.mem_inter.mpr ⟨hh,by simp⟩⟩
    exact enlarge ht.1 (Finset.subset_insert i T) f
      (mem_del.mpr ⟨hf,by simpa⟩)
  have hm := optimal hc ((Finset.card_insert_le ..).trans (by rw [ht.2,h.step]))
  exact (h.through hm (by simp)).mono_left (Finset.subset_insert ..)

lemma address (hh : g.Nonempty) (hg : g ⊆ insert l e) :
    τ (del B b.int) ≤ τ (insert g (del (del B b.int) {i})) := by
  by_contra! hn
  have hc : Clean (insert g (del (del B b.int) {i})) := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|hf
    · exact hh
    exact h.piece.clean _ (del_subset _ _ (del_subset _ _ hf))
  obtain ⟨T,ht⟩ := hc.opt
  have hm := optimal (ht.1.mono (Finset.subset_insert ..)) (by
    have := h.step;rw [ht.2];omega)
  obtain ⟨x,hx⟩ := ht.1 g (by simp)
  exact Finset.disjoint_right.mp (h.silent hm) (hg (Finset.mem_inter.mp hx).1)
    (Finset.mem_inter.mp hx).2

end Knot

end Liu757

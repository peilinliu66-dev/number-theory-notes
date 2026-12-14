module

public import OPL.Liu757.Knot

@[expose] public section

/-!
# Pinning both blocks and the enabling end
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a b : Frame α} {u v i l : α}


def socket (a b : Frame α) (i : α) : Finset α := a.int ∪ b.int ∪ {i}

namespace Knot
variable (h : Knot O E a B b e i l)
include h

lemma smallsub : del B b.int ⊆ E := (del_subset ..).trans h.proper.1
lemma pairsub : a.int ∪ b.int ⊆ verts E :=
  Finset.union_subset h.frame.inside (h.onB.inside.trans (verts_mono h.proper.1))
lemma notin (hx : x ∈ b.ext) : x ∉ a.int ∪ b.int :=
  fun hk => (Finset.mem_union.mp hk).elim (Finset.disjoint_left.mp h.disjoint (h.onB.ends hx))
    (Finset.disjoint_left.mp b.disj hx)
lemma out : l ∉ socket a b i :=
  fun hk => (Finset.mem_union.mp hk).elim (h.notin h.outer)
    (fun hi => h.diff (Finset.mem_singleton.mp hi).symm)
lemma sock : socket a b i ⊆ verts E :=
  Finset.union_subset h.pairsub
    (Finset.singleton_subset_iff.mpr (verts_mono h.proper.1 (h.onB.ends h.inner)))
lemma block_sub : a.int ⊆ socket a b i :=
  Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
lemma body_sub : b.int ⊆ socket a b i :=
  Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
lemma center : i ∈ socket a b i := by simp [socket]
lemma occupied : (socket a b i).Nonempty := ⟨i,h.center⟩
lemma fifteen : (socket a b i).card = 15 := by
  rw [socket,Finset.card_union_of_disjoint
    (Finset.disjoint_singleton_right.mpr (h.notin h.inner)),
    Finset.card_union_of_disjoint h.disj,a.seven,b.seven,Finset.card_singleton]

lemma spill : 1 ≤ deg (del B b.int) i := by
  obtain ⟨T,ht,hit⟩ := h.liveG
  exact deg_pos (ht.sub hit)

lemma exposure : 18 ≤ (pos E b.int).card := by
  have hp := pos_diff h.proper.1 b.int
  have hB := h.fixed
  have hh : a.ext.card ≤ (pos (E \ B) b.int).card := by
    have hsub := Finset.card_le_card (pos_mono (Finset.Subset.refl (E \ B)) h.internal)
    apply le_trans _ hsub
    rw [pos_right]
    calc
      _ = ∑ _x ∈ a.ext, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun x hx => deg_pos (verts_mono h.toPeel.gone (a.vext hx))
  rw [a.two] at hh
  unfold credit at hB
  omega

lemma deg_i : deg (del B b.int) i + 1 ≤ deg E i := by
  have hh := deg_del_inc B b.int i
  rw [h.onB.intact h.fixed] at hh
  have := deg_pos (b.vext h.inner)
  have := deg_subset h.proper.1 i
  omega

lemma debit : deg (del B b.int) i + 37 ≤ (pos E (socket a b i)).card + credit E a.int := by
  rw [socket,pos_add _ (Finset.disjoint_singleton_right.mpr (h.notin h.inner)),
    pos_singleton,pos_add _ h.disj]
  have := h.exposure
  have := h.deg_i
  unfold credit
  omega

lemma base : E \ B = insert e a.rows := by
  have hs := Finset.sdiff_union_of_subset h.toPeel.gone
  rw [←surplus,h.left,Finset.singleton_union] at hs
  exact hs.symm

lemma old_rows (hf : f ∈ E) :
    f ∈ a.rows ∨ f ∈ b.rows ∨ f = e ∨ f ∈ del B b.int := by
  by_cases hb : f ∈ B
  · by_cases hn : Disjoint f b.int
    · exact .inr (.inr (.inr (mem_del.mpr ⟨hb,hn⟩)))
    exact .inr (.inl (h.onB.intact h.fixed ▸ mem_inc.mpr ⟨hb,hn⟩))
  have hfe := Finset.mem_sdiff.mpr ⟨hf,hb⟩
  rw [h.base] at hfe
  exact (Finset.mem_insert.mp hfe).elim (fun hx => .inr (.inr (.inl hx))) .inl

lemma body (hf : f ∈ a.rows) : f ⊆ socket a b i := by
  intro x hx
  exact (Finset.mem_union.mp (Frame.labels hf hx)).elim
    (fun hu => h.block_sub hu) (fun hu => h.body_sub (h.internal hu))

lemma arms (hf : f ∈ b.rows) : f ⊆ insert l (socket a b i) := by
  intro x hx
  rcases Finset.mem_union.mp (Frame.labels hf hx) with hi|he
  · exact Finset.mem_insert_of_mem (h.body_sub hi)
  rw [h.endsB] at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl
  · exact Finset.mem_insert_of_mem h.center
  simp

lemma rest (hf : f ∈ del B b.int) :
    Disjoint f (a.int ∪ b.int) := by
  obtain ⟨hf,hb⟩ := mem_del.mp hf
  exact Finset.disjoint_union_right.mpr ⟨(mem_del.mp (h.sub hf)).2,hb⟩

lemma small_rows :
    del (del B b.int) {i} ⊆ del E (socket a b i) := by
  intro f hf
  obtain ⟨hf,hi⟩ := mem_del.mp hf
  exact mem_del.mpr ⟨h.smallsub hf,Finset.disjoint_union_right.mpr ⟨h.rest hf,hi⟩⟩

lemma reverse_rows (hf : f ∈ del E (socket a b i)) :
    f = e ∨ f ∈ del (del B b.int) {i} := by
  obtain ⟨hf,hg⟩ := mem_del.mp hf
  rcases h.old_rows hf with ha|hb|he|hr
  · exact False.elim (a.touch ha (hg.mono_right h.block_sub))
  · exact False.elim (b.touch hb (hg.mono_right h.body_sub))
  · exact .inl he
  exact .inr (mem_del.mpr ⟨hr,hg.mono_right (Finset.singleton_subset_iff.mpr h.center)⟩)

lemma twelve : 12 ≤ (Inc E (socket a b i)).card := by
  have hs : a.rows ∪ b.rows ⊆ Inc E (socket a b i) := by
    apply Finset.union_subset (h.frame.contacts.trans (inc_mono _ h.block_sub))
    intro f hf
    exact mem_inc.mpr ⟨h.proper.1 (h.onB.sub hf),fun h' => b.touch hf (h'.mono_right h.body_sub)⟩
  have hh := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint (Frame.rows_disj h.disj),a.six,b.six] at hh
  exact hh

lemma high : 10 ≤ (buried E (socket a b i)).card := by
  have hu : a.rows ∪ buried B b.int ⊆ buried E (socket a b i) := by
    apply Finset.union_subset
    · exact fun _ hf => mem_buried.mpr ⟨h.frame.sub hf,h.body hf⟩
    intro f hf
    obtain ⟨hf,hb⟩ := mem_buried.mp hf
    exact mem_buried.mpr ⟨h.proper.1 hf,hb.trans h.body_sub⟩
  have hd : Disjoint a.rows (buried B b.int) := Finset.disjoint_left.mpr
    fun _ hf hg => (Finset.mem_sdiff.mp (h.toPeel.gone hf)).2 (mem_buried.mp hg).1
  have hh := Finset.card_le_card hu
  rw [Finset.card_union_of_disjoint hd,a.six] at hh
  have := h.onB.fits.four
  omega

lemma pierce : ¬Disjoint e a.int := by
  intro he
  have hs : insert e (del (del B b.int) {i}) ⊆ del E (socket a b i) := by
    apply Finset.insert_subset _ h.small_rows
    exact mem_del.mpr ⟨(Finset.mem_sdiff.mp h.old).1,
      Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨he,h.is_disjoint⟩,
        Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp h.end_disjoint h.inner)⟩⟩
  have hp := h.address (h.ch.piece.clean _ (Finset.mem_sdiff.mp h.old).1)
    (Finset.subset_insert l e)
  have hh := (h.ch.piece.clean.mono (del_subset ..)).tau_mono hs
  have hk := h.ch.pin h.sock h.occupied h.frame.fits.singleton (by simpa [verts] using h.block_sub)
    h.high h.twelve
  rw [score,Finset.sum_singleton,h.fifteen,h.tight] at hk
  have := h.debit
  have := h.deltaB
  have := h.toPeel.delta
  omega

lemma cut_eq : del E (socket a b i) = del (del B b.int) {i} := by
  apply Finset.Subset.antisymm _ h.small_rows
  intro f hf
  exact (h.reverse_rows hf).resolve_left fun he =>
    h.pierce ((show f = e from he) ▸ (mem_del.mp hf).2.mono_right h.block_sub)

end Knot

end Liu757

module

public import OPL.Liu757.Stalk

@[expose] public section

/-!
# Exact external positions of a rooted family
Each participating block sees its own selected end row twice inside
and its source row once, even along chains. This is why the original
row size survives as a count with multiplicity.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a : Frame α} {u v i : α} {c : Finset α → Switch α} {p : Finset α → α}


lemma Circuit.bud_leads (h : Circuit O E A c p) : bud E A c e ⊆ leads A c := by
  intro f hf
  obtain ⟨_,_,hs⟩ := h.bud_step hf
  exact hs.main

lemma Circuit.linked (h : Circuit O E A c p) (he : e ∈ roots E A c)
    (hi : I ∈ A) (hf : f ∈ stalk E A c e) (hr : f ∈ (c I).b.rows) :
    f = (c I).leg ∧ credit E I = 1 ∧ (c I).src ∈ stalk E A c e := by
  have hn : f ≠ e := fun heq => (Finset.mem_sdiff.mp he).2
    (Finset.mem_biUnion.mpr ⟨I,hi,heq ▸ hr⟩)
  obtain ⟨g,hg,J,hj,hc,hs,hl⟩ := h.bud_step (Finset.mem_erase.mpr ⟨hn,hf⟩)
  have heq := h.leg_inj hj hi (by rw [hl];exact hr)
  subst J
  exact ⟨hl.symm,hc,by rw [hs]; exact hg⟩

lemma Circuit.step_count (h : Circuit O E A c p) (he : e ∈ roots E A c)
    (hi : I ∈ A) :
    (pos (stalk E A c e) I).card = if (c I).leg ∈ bud E A c e then 3 else 0 := by
  have hv := h.wire _ hi
  have hlink (f : Finset α) (hf : f ∈ Inc (stalk E A c e) I) :
      (c I).leg ∈ bud E A c e ∧ (f = (c I).leg ∨ f = (c I).src) := by
    obtain ⟨hf,hne⟩ := mem_inc.mp hf
    by_cases hb : f ∈ (c I).b.rows
    · obtain ⟨rfl',hs,ht⟩ := h.linked he hi hf hb
      exact ⟨h.sprout he hi hs ht,.inl rfl'⟩
    have hh := (mem_inc.mp (mem_stalk.mp hf).1).1
    obtain ⟨hc,hr⟩ := h.unlinked hi (mem_inc.mpr ⟨hh,hne⟩) hb
    exact ⟨h.sprout he hi hc (by rw [hr]; exact hf),.inr hr.symm⟩
  rw [←pos_inc]
  split
  next hw =>
    have hf := (Finset.mem_erase.mp hw).2
    obtain ⟨_,hc,ht⟩ := h.linked he hi hf hv.wing
    have hsrc := hv.fault hc
    have hn : (c I).leg ≠ (c I).src := by
      intro heq
      exact hsrc.out (heq ▸ hv.wing)
    have heq : Inc (stalk E A c e) I = {(c I).leg,(c I).src} := by
      apply Finset.Subset.antisymm
      · intro f hf
        simpa using (hlink _ hf).2
      exact Finset.insert_subset (mem_inc.mpr ⟨hf,(mem_inc.mp hv.live_leg).2⟩)
        (Finset.singleton_subset_iff.mpr (mem_inc.mpr ⟨ht,by simpa only [hv.key] using (mem_inc.mp hsrc.inc).2⟩))
    have hsingle : (c I).src ∩ I = {(c I).pt} := by simpa only [hv.key] using hsrc.one
    rw [heq,insert_count (by simpa),hv.leg_int,pos_left,Finset.sum_singleton,hsingle,
      Finset.card_singleton]
  next hw =>
    have hh : Inc (stalk E A c e) I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun _ hf => hw (hlink _ hf).1)
    simp [hh,pos_left]

lemma Circuit.stem_card (h : Circuit O E A c p) (e : Finset α) :
    (A.filter fun I => (c I).leg ∈ bud E A c e).card = (bud E A c e).card := by
  let S := A.filter (fun I => (c I).leg ∈ bud E A c e)
  have hsub : S ⊆ A := Finset.filter_subset ..
  have hi : Set.InjOn (fun I => (c I).leg) (S : Set (Finset α)) := by
    intro I hi J hj heq
    apply h.leg_inj (hsub hi) (hsub hj)
    change (c I).leg = (c J).leg at heq
    rw [heq]
    exact (h.wire _ (hsub hj)).wing
  have heq : S.image (fun I => (c I).leg) = bud E A c e := by
    apply Finset.Subset.antisymm
    · intro f hf
      obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp hf
      exact (Finset.mem_filter.mp hi).2
    intro f hf
    obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp (h.bud_leads hf)
    exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨hi,hf⟩,rfl⟩
  exact ((Finset.card_image_iff.mpr hi).symm.trans (congrArg Finset.card heq))

lemma Circuit.inner_slots (h : Circuit O E A c p) (he : e ∈ roots E A c) :
    (pos (stalk E A c e) (verts A)).card = 3 * (bud E A c e).card := by
  rw [verts,←pos_sum h.flock.disj]
  have ht := Finset.sum_congr (s₁:=A) rfl (fun _ hi => h.step_count he hi)
  simp only [id_eq]
  rw [ht,←Finset.sum_filter,Finset.sum_const,smul_eq_mul,h.stem_card,Nat.mul_comm]

lemma Circuit.stalk_slots (h : Circuit O E A c p) (he : e ∈ roots E A c) :
    (pos (stalk E A c e) (verts (stalk E A c e))).card = e.card + 3 * (bud E A c e).card := by
  have ht (f) (hf : f ∈ bud E A c e) : f.card = 3 := by
    obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp (h.bud_leads hf)
    exact (c I).b.row_size (h.wire _ hi).wing
  rw [pos_left]
  refine Eq.trans (Finset.sum_congr rfl (g := Finset.card) ?_) ?_
  · intro f hf
    rw [Finset.inter_eq_left.mpr (subset_verts hf)]
  rw [←stalk_eq he,Finset.sum_insert (by simp [bud]),
    Finset.sum_const_nat ht,Nat.mul_comm (bud E A c e).card]

lemma pos_cap (F : Family α) (I : Finset α) : pos F (verts F ∩ I) = pos F I := by
  ext x
  simp only [mem_pos,Finset.mem_inter]
  exact ⟨fun h => ⟨h.1,h.2.1.2,h.2.2⟩,fun h =>
    ⟨h.1,⟨subset_verts h.1 h.2.2,h.2.1⟩,h.2.2⟩⟩

lemma Circuit.flow (h : Circuit O E A c p) (he : e ∈ roots E A c) :
    (pos (stalk E A c e) (fruit E A c e)).card = e.card := by
  have hp := pos_add (stalk E A c e) (show Disjoint (fruit E A c e)
    (verts (stalk E A c e) ∩ verts A) from Finset.sdiff_disjoint.mono_right
      Finset.inter_subset_right)
  rw [fruit,Finset.sdiff_union_inter,pos_cap,h.inner_slots he,h.stalk_slots he] at hp
  exact (Nat.add_right_cancel hp).symm

lemma Circuit.fruit_size (h : Circuit O E A c p) (he : e ∈ roots E A c) :
    (fruit E A c e).card ≤ e.card := by
  have hv := projected_positions (stalk E A c e) (fruit E A c e)
  rw [Finset.inter_eq_right.mpr (show fruit E A c e ⊆ verts (stalk E A c e) from Finset.sdiff_subset),h.flow he] at hv
  exact hv

lemma Circuit.fruit_pos (h : Circuit O E A c p) (he : e ∈ roots E A c) :
    (fruit E A c e).Nonempty := by
  by_contra! hh
  have hc := h.flow he
  rw [hh,pos_left] at hc
  simp at hc
  obtain ⟨z,hz,_⟩ := Finset.not_disjoint_iff.mp (mem_inc.mp (Finset.mem_sdiff.mp he).1).2
  have hu := Finset.card_pos.mpr (show e.Nonempty from ⟨z,hz⟩)
  omega

end Liu757

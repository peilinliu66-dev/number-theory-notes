module

public import OPL.Liu757.Heads

@[expose] public section

/-!
# When a quiet pair cannot have a linear extension
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Shoot
variable (h : Shoot D U f x)
include h

lemma small : measure (grow D U f) = measure D + 1 := by
  rw [measure,h.room,Finset.card_insert_of_notMem h.fresh]
  have hs : (grow D U f).card = D.card := by
    rw [grow, Finset.card_insert_of_notMem h.apart,Finset.card_erase_add_one h.pair]
  rw [hs,measure];omega

lemma admissible (ha : Admiss Q D) (ht : ∀ e ∈ D ∩ Q, ¬ U ⊆ e) :
    Admiss (insert f Q) (grow D U f) := by
  apply (ha.mono (Finset.erase_subset U D)).add_tip h.three _ h.tip
    (fun hh => h.fresh (verts_mono (Finset.erase_subset ..) hh))
  intro e he
  have hp := Finset.mem_inter.mp he
  have hi := (Finset.mem_erase.mp hp.1).2
  have hn : x ∉ e := fun hx => h.fresh (subset_verts hi hx)
  have hs : f ∩ e ⊂ U := by
    have hle : f ∩ e ⊆ U := by
      intro i h'
      obtain ⟨hi,hj⟩ := Finset.mem_inter.mp h'
      rw [h.eq] at hi
      exact (Finset.mem_insert.mp hi).resolve_left (fun hh => hn (hh ▸ hj))
    exact ⟨hle,fun hg => ht e (Finset.mem_inter.mpr ⟨hi,hp.2⟩) (hg.trans Finset.inter_subset_right)⟩
  have := Finset.card_lt_card hs;rw [h.size] at this;omega

lemma rises (y : α) (hn : y ≠ x) : deg (grow D U f) y = deg D y := by
  have hd := deg_union (show Disjoint ({U} : Family α) (D.erase U) by simp) y
  have hg := deg_union (show Disjoint ({f} : Family α) (D.erase U) by simp [h.apart]) y
  rw [Finset.singleton_union, Finset.insert_erase h.pair] at hd
  rw [Finset.singleton_union] at hg
  have hs : deg {U} y = deg {f} y := by simp [deg,Finset.filter_singleton,h.eq,hn];split <;> simp
  rw [grow,hg,hd,hs]

lemma scoreless (hr : Risk Q D) (hsharp : Sharp Q D) (hh : PairCompatible D) :
    L (insert f Q) (grow D U f) = 0 := by
  by_contra! hn
  obtain ⟨I,hi⟩ := live_iff.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨b,hb,rfl⟩ := hi.1.frame
  have h1 : deg (grow D U f) x = 1 := pendant_iff.mp ⟨_,h.endpt⟩
  have hx : x ∉ b.int := fun hx => by
    have := (b.high hx).trans (deg_subset hb.sub _);omega
  have hf : f ∉ b.rows := by
    intro hf
    obtain ⟨i,hi,hj⟩ := b.order_three hf h.tip ((deg_subset hb.sub _).trans h1.le)
    have h3 := hj.trans (deg_subset hb.sub _)
    by_cases hn : i = x
    · subst i;omega
    rw [h.rises _ hn] at h3
    rw [h.eq] at hi
    have hu := (Finset.mem_insert.mp hi).resolve_left hn
    have h2 := hh.not_tip (subset_verts h.pair hu) hr.large
    have := (hr.toChallenge.pair hsharp hr.cost h.pair hu h.size h2).2.1
    omega
  have ho : b.On Q D := by
    intro g hg
    have hk := Finset.mem_inter.mp (hb hg)
    have hd : g ≠ f := fun hh => hf (hh ▸ hg)
    exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp ((Finset.mem_insert.mp hk.1).resolve_left hd)).2,
      (Finset.mem_insert.mp hk.2).resolve_left hd⟩
  have hs : (pos (grow D U f) b.int).card = (pos D b.int).card := by
    rw [pos_right,pos_right]
    exact Finset.sum_congr rfl fun i hi => h.rises i (fun hh => hx (hh ▸ hi))
  have hc := hsharp.strict ho.fits
  have hv := hi.2
  unfold credit at hv;omega
end Shoot

lemma Challenge.no_lengthen (h : Challenge O E) (hm : measure D + 1 < measure E)
    (ha : Admiss Q D) (hp : Piece D) (he : U ∈ D) (hs : U.card = 2)
    (ht : ∀ e ∈ D ∩ Q, ¬ U ⊆ e) (hx : x ∉ verts D)
    (hpos : 2 ≤ pot Q D) (hl : L Q D = 0) (hc : PairCompatible D) : False := by
  have ho : U ∉ Q := fun hh => ht U (Finset.mem_inter.mpr ⟨he,hh⟩) (Finset.Subset.refl _)
  have hi : 1 < D.card := by
    by_contra! hn
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (hs ▸ (show 0 < 2 by decide) : 0 < U.card)
    have hd : Pendant D U i := ⟨he,hi,fun hg _ => Finset.card_le_one.mp hn _ hg _ he⟩
    exact hd.fails hs.ge hc
  have hr : Risk Q D := ⟨h.under (by omega) ha hp hi,hl,hpos⟩
  have hu : Shoot D U (insert x U) x := ⟨hp,he,hs,rfl,hx⟩
  have hg := h.ih _ _ (hu.small.trans_lt hm) (hu.admissible ha ht) hu.piece
  have hs' := hu.scoreless hr (hr.strict_marked he ho) hc
  have hk := hu.exact (Finset.mem_insert_self (insert x U) Q) Q
    (fun I hI => by rw [Finset.mem_insert];exact or_iff_right (fun h => hu.apart (h ▸ hI)))
  rcases hg.bound with hb|hh
  · unfold excess at hb;omega
  exact hu.endpt.fails (by rw [hu.three];decide) hh.2.2
end Liu757

module

public import OPL.Liu757.KnotContact

@[expose] public section

/-!
# The marked replacement forces equality, with no isolated residue
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a b : Frame α} {u v i l : α}


namespace Knot

variable (h : Knot O E a B b e i l)
include h


lemma others (hr : Reduces (tether E a b i B e l) P) :
    (off E (socket a b i) P).card ≤ deg (del B b.int) i := by
  rw [←inc_singleton]
  apply Finset.card_le_card
  intro f hf
  obtain ⟨hf,hf'⟩ := mem_off.mp hf
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp hf'
  have hx₀ := Finset.disjoint_left.mp (native_disj E (socket a b i) P) hx'
  have hd := hr.toPacking.new_disj E (socket a b i)
  rw [h.pend_new hr] at hd
  have hx₁ : x ∉ pendant B e l := fun hp =>
    Finset.disjoint_left.mp hd hx' (subset_verts (Finset.mem_singleton_self _) hp)
  obtain ⟨hf,hd⟩ := mem_inc.mp hf
  rcases h.old_rows hf with ha|hb|rfl|hg
  · exact False.elim (hx₀ (h.body ha hx))
  · exact False.elim (hx₁ (Finset.mem_insert.mpr (.inl
      ((Finset.mem_insert.mp (h.arms hb hx)).resolve_right hx₀))))
  · have hxB : x ∈ verts B := by
      rw [h.toPeel.ground]
      exact Finset.mem_sdiff.mpr ⟨subset_verts hf hx,fun hh => hx₀ (h.block_sub hh)⟩
    exact False.elim (hx₁ (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hx,hxB⟩)))
  exact mem_inc.mpr ⟨hg,fun h' => hd (Finset.disjoint_union_right.mpr ⟨h.rest hg,h'⟩)⟩

lemma charge (hr : Reduces (tether E a b i B e l) P) :
    4 * ((verts E).card : ℤ) - 4 * (verts (total P)).card - 60 +
      1 + 2 * deg (del B b.int) i +
      (missingRows E (socket a b i) P).card + bonus O (Inc E (socket a b i)) ≤
      ∑ F ∈ P, residual E (patchLabel O E (socket a b i) e) (socket a b i) F := by
  have hh := h.amend.full_ledger hr h.frame.fits.singleton h.ch.admiss
    (by simpa [verts] using h.block_sub)
  rw [h.pend_new hr,h.tight,score,Finset.sum_singleton,h.cost] at hh
  have := h.rate
  have := h.debit
  have := h.toPeel.delta
  have := h.deltaB
  have := h.gap
  omega

lemma exhaust (hr : Reduces (tether E a b i B e l) P) :
    (∃ F, P = {F}) ∧ verts (total P) = verts E \ socket a b i ∧
      bonus O (Inc E (socket a b i)) = 0 := by
  have hh := h.charge hr
  rw [←partition] at hh
  have hh' := h.paid hr
  have hm := h.spill
  have hs := (verts_mono hr.sub).trans h.whole
  have ht := Finset.card_le_card hs
  have hc := Finset.card_sdiff_add_card_eq_card h.sock
  rw [h.fifteen] at hc
  have hz : native E (socket a b i) P = ∅ := by
    by_contra hn
    have hn' := Finset.nonempty_iff_ne_empty.mpr hn
    have : 0 < (native E (socket a b i) P).card := Finset.card_pos.mpr hn'
    have := h.amend.home h.ch hr (pin_delete h.sock h.occupied) hn'
    have := h.others hr
    omega
  rw [hz,Finset.sum_empty] at hh
  refine ⟨?_,Finset.eq_of_subset_of_card_le hs (by omega),by omega⟩
  obtain ⟨F,hf,hf'⟩ := mem_total.mp (h.pend_needed hr)
  refine ⟨F,Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hf)⟩
  intro D hd
  have hs : ¬D ⊆ del E (socket a b i) := fun hs =>
    Finset.notMem_empty _ (hz ▸ mem_native.mpr ⟨hd,hs⟩)
  obtain ⟨g,hg,hg'⟩ := Finset.not_subset.mp hs
  have hg'' := (Finset.mem_union.mp (hr.sub (sub_total hd hg))).resolve_left hg'
  rw [Finset.mem_singleton.mp hg''] at hg
  exact Finset.mem_singleton.mpr (by
    by_contra hn
    exact Finset.disjoint_left.mp (hr.disj hd hf hn)
      (subset_verts hg (Finset.mem_insert_self ..))
      (subset_verts hf' (Finset.mem_insert_self ..)))

lemma full_hit (hf : F ⊆ tether E a b i B e l) (hv : verts F = verts E \ socket a b i)
    (hz : bonus O (Inc E (socket a b i)) = 0) :
    2 ≤ (pos (del B b.int \ F) (verts F)).card := by
  obtain ⟨T,ht,hit⟩ := h.liveG
  obtain ⟨g,hg,hig⟩ := mem_verts.mp (ht.sub hit)
  have hI : g ∈ Inc E (socket a b i) :=
    mem_inc.mpr ⟨h.smallsub hg,Finset.not_disjoint_iff.mpr ⟨i,hig,h.center⟩⟩
  have hc := bonus_one O hI
  unfold prem at hc
  have := (fee_range O g).1
  have hn : g ∉ F := fun hh => (Finset.mem_sdiff.mp
    (h.whole (verts_mono hf (subset_verts hh hig)))).2 h.center
  have hb : g.erase i ⊆ verts F := by
    rw [hv]
    intro x hx
    obtain ⟨hxi,hx⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_sdiff.mpr ⟨subset_verts (h.smallsub hg) hx,fun hs =>
      (Finset.mem_union.mp hs).elim (Finset.disjoint_left.mp (h.rest hg) hx)
        (fun hx' => hxi (Finset.mem_singleton.mp hx'))⟩
  apply le_trans _ (Finset.card_le_card
    (pos_mono (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hg,hn⟩)) hb))
  rw [pos_left,Finset.sum_singleton,Finset.inter_eq_right.mpr (Finset.erase_subset ..)]
  have := Finset.card_erase_add_one hig
  omega

theorem impossible : False := by
  obtain ⟨P,hr⟩ := h.amend.admiss.clean.reduce
  obtain ⟨⟨F,rfl⟩,hv,hz⟩ := h.exhaust hr
  rw [total_singleton] at hv
  have hs : F ⊆ tether E a b i B e l := by simpa using hr.sub
  have := h.full_hit hs hv hz
  have := h.junction hs (hr.piece _ (Finset.mem_singleton_self _))
  have hk := h.charge hr
  rw [Finset.sum_singleton,total_singleton,hv] at hk
  have hc := Finset.card_sdiff_add_card_eq_card h.sock
  rw [h.fifteen] at hc
  have := h.spill
  omega

end Knot

end Liu757

module

public import OPL.Liu757.Channel

@[expose] public section

/-!
# A full component count, also after the old removals
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

lemma other (d : Dock α) (v : α) : ∃ e ∈ d.core, v ∉ e := by
  by_contra! hn
  have hh : d.core ⊆ fan d.core v := fun i hi => mem_fan.mpr ⟨hi,hn _ hi⟩
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < d.core.card by rw [d.five];decide)
  have hi := d.figure.degree (subset_verts he (hn e he))
  have hs : d.core.card ≤ deg d.core v := (Finset.card_le_card hh).trans (inc_singleton _ _).le
  rw [d.five] at hs; omega

namespace Berthed
variable (h : Berthed d P)
include h

lemma three (hw : d.secure) (hd : D ∈ P) : 3 ≤ (d.hoops D).card := by
  obtain ⟨x,hx,hn⟩ := h.elsewhere hw hd
  by_cases hx' : x ∉ verts d.sand
  · exact h.lone hw hd hx hn hx'
  push Not at hx'
  obtain ⟨f,hf,hf'⟩ := mem_verts.mp hx'
  let B := Inc d.sand (verts D)
  have hb : B.Nonempty := ⟨f,mem_inc.mpr ⟨hf,Finset.not_disjoint_iff.mpr ⟨x,hf',hx⟩⟩⟩
  have hs : B ⊆ d.sand := Finset.filter_subset ..
  have hh := d.sea_far hs
  have hr : B ⊂ d.E := Finset.ssubset_of_subset_of_ssubset hs d.cut
  obtain ⟨e,he,hno,hne⟩ := links_live d.src.piece.joined hr hb
  have hI : e ∈ Inc d.land (d.hoops D) := h.through hd
    (mem_inc.mpr ⟨Finset.mem_sdiff.mpr ⟨he,hno⟩,hne⟩)
  obtain ⟨u,hu,hv⟩ := Finset.not_disjoint_iff.mp (mem_inc.mp hI).2
  have hu' := (hoop_iff.mp hv)
  have hC := Wheel.calm hw (d.rim_low hu'.1 hu'.2.1)
  have hB : B ⊆ del d.E {u} := by
    intro i hi
    exact mem_del.mpr ⟨hr.1 hi,Finset.disjoint_singleton_right.mpr
      (fun hk => Finset.disjoint_left.mp hh (subset_verts hi hk) hu'.1)⟩
  obtain ⟨g,hg,hng⟩ := d.other u
  have hg' : g ∈ del d.E {u} := mem_del.mpr ⟨d.inside hg,Finset.disjoint_singleton_right.mpr hng⟩
  have hdg : Disjoint g (verts B) := hh.symm.mono_left (subset_verts hg)
  have hnb : g ∉ B := fun hi => (Finset.mem_sdiff.mp (d.sand_in (hs hi))).2 hg
  have hno' := hC.unit.no_bridge hC.clear.size hB hb hg' hnb hdg
  have ha : Inc (del d.E {u} \ B) (verts B) ⊆ (Inc d.land (d.hoops D)).erase e := by
    intro i hi
    obtain ⟨hi,hk⟩ := mem_inc.mp hi
    obtain ⟨hi,hni⟩ := Finset.mem_sdiff.mp hi
    have hh := mem_del.mp hi
    refine Finset.mem_erase.mpr ⟨?_,h.through hd (mem_inc.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hh.1,hni⟩,hk⟩)⟩
    intro heq;subst i
    exact Finset.disjoint_left.mp hh.2 hu (Finset.mem_singleton_self _)
  have hk := hno'.trans (Finset.card_le_card ha)
  have hsz := Finset.card_erase_add_one hI
  have := d.hoop_charge D
  omega

lemma two (hw : d.secure) : P.card ≤ 2 := by
  have hh : (P : Set (Family α)).PairwiseDisjoint d.hoops := by
    intro D hd F hf hne
    exact Finset.disjoint_left.mpr (fun i hi hi' => Finset.disjoint_left.mp (h.red.disj hd hf hne)
      (hoop_iff.mp hi).2.2 (hoop_iff.mp hi').2.2)
  have hs := Finset.sum_le_sum (s:=P) fun D hd => h.three hw hd
  rw [Finset.sum_const,smul_eq_mul,←Finset.card_biUnion hh] at hs
  have hc : P.biUnion d.hoops ⊆ (verts d.core).erase d.hub :=
    Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset ..
  have hu := hs.trans (Finset.card_le_card hc)
  rw [Finset.card_erase_of_mem (d.loc 0),d.seven] at hu
  omega

lemma one (hw : d.secure) (hv : d.top ∈ total P) : P.card ≤ 1 := by
  have all : ∀ D ∈ P, d.top ∈ D := by
    intro D hd
    by_contra ht
    have hs : d.hoops D ⊆ {d.ρ 5,d.ρ 6} := by
      intro v hv'
      obtain ⟨hc,hn,ha⟩ := hoop_iff.mp hv'
      have hk : d.collapse v ∉ d.top := fun hh => ht (h.red.toPacking.used hd hv ha hh)
      rw [d.names] at hc
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
      rw [d.collapse_on] at hk
      fin_cases i <;> simp [top,hub,Masts.hinge] at hn hk ⊢
    have hh := (h.three hw hd).trans (Finset.card_le_card hs)
    rw [Finset.card_pair (d.nodup (by decide))] at hh;omega
  apply Finset.card_le_one.mpr
  intro D hd F hf
  by_contra hn
  exact Finset.disjoint_left.mp (h.red.disj hd hf hn)
    (subset_verts (all D hd) (Finset.mem_insert_self ..))
    (subset_verts (all F hf) (Finset.mem_insert_self ..))

end Berthed

lemma Smooth.few (h : Smooth d) (hw : d.secure) (ha : Admiss d.seam d.deck) : d.Few := by
  intro P hp
  have hb : Berthed d P := by
    refine ⟨hp,?_⟩
    intro e he
    exact (h.vault ha).connected_rows hp rfl _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
      (.inl (h.new _ he))
  by_cases hv : d.top ∈ total P
  · exact (hb.one hw hv).trans (Nat.le_add_right ..)
  have hs : d.Anchor.a P = 1 := Vault.lost_one.mpr hv
  rw [hs];exact hb.two hw
end Dock
end Liu757

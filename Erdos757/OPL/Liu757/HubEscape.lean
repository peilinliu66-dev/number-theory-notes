module

public import OPL.Liu757.OtherShadow

@[expose] public section

/-!
# The opposite rail automatically pays for a third link
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Ashore
variable {d : Quay α} (h : Ashore d (d.ρ 0) P D)
include h


lemma escape (hP : P = {D,F}) (hf : F ∈ P) (hne : D ≠ F)
    (hb : d.bar ∉ D) (hk : (rejected d.E P).card ≤ seats d.E F + 3)
    (ht : ∀ g ∈ rejected d.E P, g ∉ d.spokes → ¬Disjoint g (verts F)) : False := by
  let N := rejected d.E P \ d.spokes
  have hc : N.card ≤ seats d.E F := by
    have hh := Finset.card_sdiff_add_card_eq_card h.spokesOff
    rw [d.spokeCard] at hh
    unfold N;omega
  obtain ⟨V,hv,hv'⟩ := h.cap hf N (Finset.sdiff_subset.trans (rejected_at hf))
    (fun g hg => ht g (Finset.mem_sdiff.mp hg).1 (Finset.mem_sdiff.mp hg).2) hc
  have he {g : Finset α} (hg : g ∈ d.E) (hd : g ∉ D) (hn : g ∉ d.spokes) :
      (g ∩ V).Nonempty := by
    rcases pairEdge (d:=d) hP hg hd with hm|hm
    · exact hv.1 g hm
    exact hv' g (Finset.mem_sdiff.mpr ⟨hm,hn⟩)
  apply h.bypass (he d.barIn hb (fun hg => d.barNo (mem_fan.mp (d.fanSpokes hg)).2))
    (fun _ hg hd hn => he hg hd hn)
  rw [hv.2]
  exact h.pairFee hP hne

attribute [local irreducible] f7
set_option maxHeartbeats 1100000 in
lemma fiveGone [Infinite α] (hr : (rejected d.E P).card = 5)
    (hs : Saturated d.E P) (hk : pot d.Q D = 2) (hl : L d.Q D = 0)
    (ht : seats d.E D = 2) : False := by
  obtain ⟨F,hf,hn,hP,hv,hi⟩ := h.secondFive hr hs hk ht
  have h2 := (h.big_block hf hv hi).2.2.2.2
  have hb : d.bar ∉ D := fun he => h.gemOff (i:=0) rfl hk hl (d.actor 2)
    (by simp [d.mark,d.name]) (subset_verts he (by simp [Quay.bar]))
  exact h.escape hP hf hn hb (by omega) (fun _ hg hne =>
    h.costlyGem hP hk hl (h.limits.2.2.2.1 (by omega)) hg hne)

omit h in
lemma spokesFull (hb : d.bar ∈ F) (he : e ∈ d.spokes) : ¬ Disjoint e (verts F) := by
  simp only [Quay.spokes,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact Finset.not_disjoint_iff.mpr
      ⟨d.ρ 2,by simp [Quay.sOne],subset_verts hb (by simp [Quay.bar])⟩
  · exact Finset.not_disjoint_iff.mpr
      ⟨d.ρ 4,by simp [Quay.sTwo],subset_verts hb (by simp [Quay.bar])⟩
  exact Finset.not_disjoint_iff.mpr
    ⟨d.ρ 6,by simp [Quay.sThree],subset_verts hb (by simp [Quay.bar])⟩

omit h in
lemma oneCovered (hu : u ∈ d.Z) (hv : u ∈ V) :
    ∃ f ∈ d.spokes, (f ∩ V).Nonempty := by
  rw [d.mark] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact ⟨d.sOne,by simp [Quay.spokes],_,Finset.mem_inter.mpr ⟨by simp [Quay.sOne],hv⟩⟩
  · exact ⟨d.sTwo,by simp [Quay.spokes],_,Finset.mem_inter.mpr ⟨by simp [Quay.sTwo],hv⟩⟩
  exact ⟨d.sThree,by simp [Quay.spokes],_,Finset.mem_inter.mpr ⟨by simp [Quay.sThree],hv⟩⟩

lemma fourGone [Infinite α] (hr : (rejected d.E P).card = 4) (ho : rejected d.E P ⊆ d.Q) :
    False := by
  obtain ⟨F,hf,hn,hP,hb⟩ := h.secondFour hr
  obtain ⟨g,hg,hns,hR,h0⟩ := h.anchorFour hr
  have hb' : d.bar ∉ D := fun hd => Finset.disjoint_left.mp
    (h.pack.edges h.picked hf hn) hd hb
  have hsb := h.seat_bounds hf
  have hfall : Disjoint g (verts F) := by
    by_contra hne
    apply h.escape hP hf hn hb' (by omega)
    intro e he hv
    rw [hR] at he
    rwa [(Finset.mem_insert.mp he).resolve_right hv]
  have hfeq : seats d.E F = 2 := by
    by_contra hn2
    obtain ⟨ht,_,ht'⟩ := h.pairEqs hn hP
    have := h.upper
    have := h.four
    have := h.fourEyes
    have := h.floor
    have hF : pot d.Q F ≤ 1 := by
      by_contra! hh
      have := h.five hf (by omega) (by omega)
      omega
    have h3 : 3 ≤ (ports d.E F).card := by
      rw [←d.spokeCard]
      apply le_trans _ (show (Inc (d.E \ F) (verts F)).card ≤ (ports d.E F).card from inc_le_pos ..)
      exact Finset.card_le_card (fun _ he => mem_inc.mpr
        ⟨rejected_at hf (h.spokesOff he),spokesFull (d:=d) hb he⟩)
    have := h.eyesPrice
    have := (h.block_price h.picked).1
    rcases (h.good D h.picked).bound with hx|⟨hk,hl,_⟩
    · unfold excess at hx;omega
    exact (h.costlyGem hP hk hl ho hg hns) hfall
  have he := (Finset.mem_sdiff.mp hg).1
  have hg2 := d.ctx.big he
  obtain ⟨u,hu,hne⟩ := Finset.exists_mem_ne hg2 (d.ρ 0)
  have huD := (h.pairLive hP he hu hne).resolve_right (Finset.disjoint_left.mp hfall hu)
  have hd := h.pack.piece _ h.picked
  obtain ⟨V,hv,hv'⟩ := hd.crit.available hd.clean huD
  obtain ⟨v,hvZ⟩ := hv.1 _ h.mark
  obtain ⟨f,hw,hw'⟩ := oneCovered (d:=d) (Finset.mem_inter.mp hvZ).1 (Finset.mem_inter.mp hvZ).2
  have h2 : (d.spokes.erase f).card ≤ seats d.E F := by
    have := Finset.card_erase_add_one hw
    rw [d.spokeCard] at this
    omega
  obtain ⟨T,ht,ht'⟩ := h.cap hf (d.spokes.erase f)
    ((Finset.erase_subset ..).trans (h.spokesOff.trans (rejected_at hf)))
    (fun _ hE => spokesFull (d:=d) hb (Finset.mem_erase.mp hE).2) h2
  have hsafe : IsTransversal d.E (T ∪ V) := by
    intro e hE
    by_cases hd' : e ∈ D
    · exact enlarge hv.1 Finset.subset_union_right _ hd'
    rcases pairEdge (d:=d) hP hE hd' with hem|hem
    · exact enlarge ht.1 Finset.subset_union_left _ hem
    rw [hR] at hem
    rcases Finset.mem_insert.mp hem with rfl|hem
    · exact ⟨_,Finset.mem_inter.mpr ⟨hu,Finset.mem_union_right _ hv'⟩⟩
    by_cases heq : e = f
    · subst e
      exact hw'.mono (Finset.inter_subset_inter (Finset.Subset.refl _) Finset.subset_union_right)
    exact enlarge ht' Finset.subset_union_left _ (Finset.mem_erase.mpr ⟨heq,hem⟩)
  have := (tau_le hsafe).trans (Finset.card_union_le ..)
  rw [ht.2,hv.2] at this
  exact (h.pairFee hP hn).not_ge this

end Ashore

lemma Quay.centre [Infinite α] (d : Quay α) : deg d.E (d.ρ 0) = 3 := by
  have hl := d.ctx.highNeighbors d.oneYes d.oneIn (by simp [Quay.sOne])
    d.oneNo (by simp [d.name])
  have hu := d.ctx.degree (d.here 0)
  by_contra hh
  obtain ⟨P,D,h⟩ := d.reduce (d.here 0) (by simp [d.mark,d.name]) (by omega)
  rcases h.centreBound h.fourEyes with ⟨hr,ho⟩|⟨hr,hs,hk,hl,_,ht,_⟩
  · exact h.fourGone hr ho
  exact h.fiveGone hr hs hk hl ht

end Liu757

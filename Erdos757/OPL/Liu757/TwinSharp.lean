module

public import OPL.Liu757.TwinFans

@[expose] public section

/-!
# Every common-terminal deletion is pair-compatible, zero-score and sharp
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma spare_fan_row (hd : 2 ≤ deg D v) (Z : Finset α) :
    ∃ f ∈ D, v ∈ f ∧ f ≠ Z := by
  have hc : 0 < ((fan D v).erase Z).card := by
    rw [Finset.card_pos]
    by_contra hg
    have hs : fan D v ⊆ {Z} := by
      intro f hf
      rw [Finset.mem_singleton]
      exact by_contra fun hn => hg ⟨_,Finset.mem_erase.mpr ⟨hn,hf⟩⟩
    have := Finset.card_le_card hs
    rw [fan,inc_singleton,Finset.card_singleton] at this
    omega
  obtain ⟨f,hf⟩ := Finset.card_pos.mp hc
  obtain ⟨hn,hf⟩ := Finset.mem_erase.mp hf
  exact ⟨f,(mem_fan.mp hf).1,(mem_fan.mp hf).2,hn⟩

lemma CommonRow.far (h : CommonRow Z A B) (hl : IsL3 (E ∩ O))
    (hb : B ⊆ E ∩ O) (hz : Z ∈ B)
    (hd : 2 ≤ deg B v) (hv : v ∈ Z) (hg : g ∈ A) (hn : v ∉ g) :
    ∃ f ∈ fan E v, Disjoint f g := by
  obtain ⟨f,hf,he,hne⟩ := spare_fan_row hd Z
  refine ⟨f,mem_fan.mpr ⟨(Finset.mem_inter.mp (hb hf)).1,he⟩,?_⟩
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hz' : i ∈ Z := h.2 ▸ Finset.mem_inter.mpr ⟨subset_verts hg hj,subset_verts hf hi⟩
  exact hne (linear_eq hl (hb hf) (hb hz) he hv hi hz' (fun he => hn (he.symm ▸ hj)))

namespace Marina
variable (h : Marina O E Q Z A B)
include h

lemma calm (hv : v ∈ Z) : Calmed O E Q Z v := by
  apply (h.wickAt hv).alternative.resolve_right
  rintro ⟨b,hw⟩
  obtain ⟨g,x,hg⟩ := hw.onlyProng h.toGlow
  have hn : v ∉ g := Finset.disjoint_singleton_right.mp (mem_del.mp hg.live).2
  have hz := hg.touch _ (mem_fan.mpr ⟨h.mark,hv⟩)
  rcases Finset.mem_union.mp (h.side (mem_del.mp hg.live).1 (fun hh => hz hh.symm)) with ha|hb
  · obtain ⟨f,hf,hdis⟩ := h.pair.far h.lin h.enclosed h.onRight (h.rightDeg hv) hv ha hn
    exact hg.touch _ hf hdis
  obtain ⟨f,hf,hdis⟩ := h.pair.symm.far h.lin h.first.sub h.onLeft (h.leftDeg hv).ge hv hb hn
  exact hg.touch _ hf hdis

lemma highNeighbors (hv : v ∈ Z) (he : e ∈ E) (hve : v ∈ e) (hi : i ∈ e) (hne : i ≠ v) :
    3 ≤ deg E i := (h.calm hv).away (mem_fan.mpr ⟨he,hve⟩) hi hne

lemma strong (hv : v ∈ Z) : Sharp O (del E {v}) := (h.calm hv).arm_sharp

end Marina
end Liu757


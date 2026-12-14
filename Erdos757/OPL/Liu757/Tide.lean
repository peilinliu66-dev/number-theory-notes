module

public import OPL.Liu757.Lifeline

@[expose] public section

/-!
# Charging the exterior triple without extra support cost
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

namespace Trio
variable (h : Trio d x y z)
include h

lemma tone (he : e ∈ d.sand) : e ∈ d.hue x y z ↔ e ∈ d.O := by
  have hn : e ≠ {x,y,z} := by rintro rfl;exact h.fresh he
  simp [hue,hn]

lemma old : d.line x y z ∩ d.hue x y z = d.sand ∩ d.O := by
  ext g
  simp only [line,hue,Finset.mem_inter,Finset.mem_insert,Finset.mem_erase]
  have hn := h.fresh
  grind

lemma admiss : Admiss (d.hue x y z) (d.line x y z) := by
  constructor
  · intro e he
    rcases Finset.mem_insert.mp he with rfl|hh
    · exact Finset.insert_nonempty ..
    exact d.sea.clean _ hh
  · intro e he
    rcases Finset.mem_insert.mp he with rfl|hh
    · exact h.three_tips.le
    exact d.sea.size _ hh
  rw [h.old];exact d.sea.ordinary

lemma tips (hi : i ∈ ({x,y,z} : Finset α)) : i ∈ verts d.E ∧ i ∉ verts d.core := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact ⟨subset_verts (Finset.mem_sdiff.mp h.one).1 (by simp [gang]),h.xout⟩
  · exact ⟨subset_verts (Finset.mem_sdiff.mp h.two).1 (by simp [gang]),h.yout⟩
  exact ⟨subset_verts (Finset.mem_sdiff.mp h.three).1 (by simp [gang]),h.zout⟩

lemma far : verts (d.line x y z) ⊆ verts d.E \ verts d.core := by
  intro i hi
  obtain ⟨e,he,hv⟩ := mem_verts.mp hi
  rcases Finset.mem_insert.mp he with rfl|hh
  · exact Finset.mem_sdiff.mpr (h.tips hv)
  exact Finset.mem_sdiff.mpr ⟨subset_verts (mem_del.mp hh).1 hv,d.leave hh hv⟩

lemma smaller : measure (d.line x y z) < measure d.E := by
  have hs := Finset.card_le_card (h.far.trans Finset.sdiff_subset)
  have hq : d.crowd.card + d.sand.card = d.E.card := inc_card_add_del .. 
  rw [h.eight] at hq
  have hc : (d.line x y z).card = d.sand.card + 1 := Finset.card_insert_of_notMem h.fresh
  unfold measure;omega

lemma fee_paid : bill (d.hue x y z) (d.line x y z) + 13 ≤ bill d.O d.E := by
  have he : bill (d.hue x y z) d.sand = bill d.O d.sand := by
    apply Finset.sum_congr rfl
    intro g hg
    simp only [fee,h.tone hg]
  have hh : bill (d.hue x y z) (d.line x y z) = 3 + bill d.O d.sand := by
    rw [← he,line,bill,Finset.sum_insert h.fresh,fee_mark h.three_tips (by simp [hue])]
    rfl
  have hl := bill_lower d.O d.crowd
  rw [h.eight] at hl
  have hq := bill_diff d.O (show d.sand ⊆ d.E from del_subset ..)
  have ha : d.E \ d.sand = d.crowd := inc_del ..
  rw [ha] at hq
  omega

lemma high : 3 ≤ pot (d.hue x y z) (d.line x y z) := by
  obtain ⟨T,ht⟩ := h.admiss.clean.opt
  have ht' := h.rescue ht.1
  rw [ht.2] at ht'
  have hi := Finset.card_le_card h.far
  have hn := Finset.card_sdiff_add_card_eq_card (verts_mono d.inside)
  rw [d.seven] at hn
  have hm := h.fee_paid
  have hl := d.src.high
  unfold pot potOn at hl ⊢
  omega

end Trio
end Dock
end Liu757

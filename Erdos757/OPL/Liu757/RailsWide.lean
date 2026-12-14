module

public import OPL.Liu757.Watermark

@[expose] public section

/-!
# The common lower and upper clearing prices for the arm terminals
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

lemma width (hw : d.secure) (hs : F ⊆ d.wires)
    (hi : verts F ⊆ verts d.core ∪ U) :
    (F.card : ℤ) ≤ railRank d.board U + 1 := by
  obtain ⟨J,hj⟩ := rail_exists d.board U
  have hc : d.core ∪ F ⊆ d.crowd := by
    rw [d.wireshore];exact Finset.union_subset_union (Finset.Subset.refl _) hs
  have hd : Disjoint d.core F := Finset.disjoint_left.mpr fun e he hh =>
    (Finset.mem_sdiff.mp (mem_inc.mp (hs hh)).1).2 he
  have ha : J ⊆ d.sand := hj.sub.trans Finset.inter_subset_left
  have hd' : Disjoint (d.core ∪ F) J := (inc_disj d.E (verts d.core)).mono hc ha
  have hn : (d.core ∪ F ∪ J).Nonempty := by
    obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < d.core.card by rw [d.five];decide)
    exact ⟨_,Finset.mem_union_left _ (Finset.mem_union_left _ he)⟩
  have hl := d.src.gap (D:=d.core ∪ F ∪ J) (Finset.union_subset
    (hc.trans (wire_tag hw)) (hj.sub.trans
      (Finset.inter_subset_inter (del_subset ..) (Finset.Subset.refl _)))) hn
  have hv : verts (d.core ∪ F ∪ J) ⊆ verts d.core ∪ (U ∪ verts J) := by
    rw [verts_union,verts_union]
    intro i hh
    simp only [Finset.mem_union] at hh ⊢
    rcases hh with (h|h)|h
    · exact .inl h
    · rcases Finset.mem_union.mp (hi h) with hh|hh
      · exact .inl hh
      exact .inr (.inl hh)
    exact .inr (.inr h)
  have hq := hl.trans ((Finset.card_le_card hv).trans (Finset.card_union_le ..))
  rw [Finset.card_union_of_disjoint hd',Finset.card_union_of_disjoint hd,d.five,d.seven] at hq
  rw [hj.value,rankBill]
  omega

lemma TideMark.cap (h : d.TideMark D) (hb : (verts D).card ≤ D.card + 1)
    (hi : U ⊆ verts D) (hc : Disjoint U (verts d.core)) :
    railRank d.board U + (verts D ∩ verts d.core).card ≤
      ((D \ d.board).card : ℤ) + 1 := by
  have hs : (D ∩ d.board) ⊆ d.sand := Finset.inter_subset_right.trans Finset.inter_subset_left
  have hd := d.sea_far hs
  have ht : U ∪ verts (D ∩ d.board) ⊆ verts D \ verts d.core := by
    intro i hh
    rcases Finset.mem_union.mp hh with hh|hh
    · exact Finset.mem_sdiff.mpr ⟨hi hh,Finset.disjoint_left.mp hc hh⟩
    exact Finset.mem_sdiff.mpr ⟨verts_mono Finset.inter_subset_left hh,Finset.disjoint_left.mp hd hh⟩
  have hq := rail_le (show D ∩ d.board ⊆ d.board from Finset.inter_subset_right) U
  rw [rankBill] at hq
  have hk := Finset.card_le_card ht
  have hu := Finset.card_sdiff_add_card_inter (verts D) (verts d.core)
  have hr := Finset.card_sdiff_add_card_inter D d.board
  omega

lemma TideMark.top_cap (h : d.TideMark D) (hb : (verts D).card ≤ D.card + 1)
    (ht : d.top ∈ D) (hi : U ⊆ verts D) (hc : Disjoint U (verts d.core))
    (hk : (D \ d.board).card ≤ k + 1) : railRank d.board U + 1 ≤ k := by
  have hh := h.cap hb hi hc
  have hs : d.top ⊆ verts D ∩ verts d.core := Finset.subset_inter (subset_verts ht)
    ((subset_verts (show d.top ∈ d.fixed from Finset.mem_insert_self ..)).trans d.internal)
  have hg := Finset.card_le_card hs
  rw [d.head3] at hg
  omega

end Dock
end Liu757

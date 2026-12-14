module

public import OPL.Liu757.Bicut

@[expose] public section

/-!
# Crossing and private rows at a split
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {C : Family α}

namespace Bicut

variable (h : Bicut O E v B C)
include h


lemma capacity : 1 < (Inc (fan E v) (verts B)).card := by
  have hs := h.piece.singleton.count_lt (E:=E) (by simpa [Inside] using h.proper)
    h.high.piece (Finset.singleton_nonempty _)
  have hk : links E {B} ⊆ Inc (fan E v) (verts B) := by
    intro g hg
    obtain ⟨he,hn,ht⟩ := mem_links.mp hg
    rw [total_singleton] at hn ht
    rw [←h.entire] at he
    refine mem_inc.mpr ⟨?_,ht⟩
    rcases Finset.mem_union.mp he with hbc|hf
    · have hc := (Finset.mem_union.mp hbc).resolve_left hn
      exact False.elim (ht (h.disj.symm.mono_left (subset_verts hc)))
    exact hf
  rw [Finset.card_singleton] at hs
  exact hs.trans_le (Finset.card_le_card hk)

lemma more (he : e ∈ fan E v) (hf : f ∈ fan E v) (hne : e ≠ f)
    (hd : Disjoint e (verts B)) : ¬Disjoint f (verts B) := by
  intro hd'
  have hs : Inc (fan E v) (verts B) ⊆ ((fan E v).erase e).erase f := by
    intro l hl
    obtain ⟨hl,hn⟩ := mem_inc.mp hl
    exact Finset.mem_erase.mpr ⟨by rintro rfl;contradiction,Finset.mem_erase.mpr
      ⟨by rintro rfl;contradiction,hl⟩⟩
  have hf' := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne.symm,hf⟩ :
    f ∈ (fan E v).erase e)
  have := Finset.card_erase_add_one he
  have := h.site.fan_size
  have := h.capacity.trans_le (Finset.card_le_card hs)
  omega

lemma only (he : e ∈ fan E v) (hd : Disjoint e (verts C)) :
    e.erase v ⊆ verts B := by
  intro x hx
  obtain ⟨hn,hx⟩ := Finset.mem_erase.mp hx
  exact (h.outside he hx hn).resolve_right (Finset.disjoint_left.mp hd hx)

lemma two (he : e ∈ fan E v) : (e.erase v).card = 2 := by
  obtain ⟨he,hv⟩ := mem_fan.mp he
  have := Finset.card_erase_add_one hv
  rw [h.high.size he] at this;omega

lemma order (he : e ∈ fan E v) (hd : Disjoint e (verts C)) :
    ∃ f g, fan E v = {e,f,g} ∧ e ≠ f ∧ e ≠ g ∧ f ≠ g ∧
      ¬Disjoint f (verts B) ∧ ¬Disjoint f (verts C) ∧ ¬Disjoint g (verts C) := by
  obtain ⟨f,g,hfg,hs⟩ := Finset.card_eq_two.mp (show ((fan E v).erase e).card = 2 by
    have := Finset.card_erase_add_one he;rw [h.site.fan_size] at this;omega)
  obtain ⟨hf',hf⟩ := Finset.mem_erase.mp (show f ∈ (fan E v).erase e by simp [hs])
  obtain ⟨hg',hg⟩ := Finset.mem_erase.mp (show g ∈ (fan E v).erase e by simp [hs])
  have hm : fan E v = {e,f,g} := by rw [←hs,Finset.insert_erase he]
  have hd₁ := h.flip.more he hf hf'.symm hd
  have hd₂ := h.flip.more he hg hg'.symm hd
  by_cases h₁ : Disjoint f (verts B)
  · exact ⟨g,f,by rw [hm];ext;simp;tauto,hg'.symm,hf'.symm,hfg.symm,
      h.more hf hg hfg h₁,hd₂,hd₁⟩
  exact ⟨f,g,hm,hf'.symm,hg'.symm,hfg,h₁,hd₁,hd₂⟩

lemma deny (hs : fan E v = {e,f,g}) (hg : ¬Disjoint g (verts C)) :
    ¬Can B {e,f} := by
  rintro ⟨T,hT,ht⟩
  obtain ⟨x,hx,hxc⟩ := Finset.not_disjoint_iff.mp hg
  obtain ⟨U,hU,hu⟩ := h.flip.piece.crit.available h.flip.piece.clean hxc
  have ht' := enlarge ht (Finset.subset_union_left (s₂:=U))
  have he := join_covers (hT.1.union hU.1) (trans3 hs
    (ht' e (by simp)) (ht' f (by simp)) ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_union_right _ hu⟩⟩)
  rw [h.entire] at he
  have hc := (tau_le he).trans (Finset.card_union_le ..)
  rw [hT.2,hU.2] at hc
  have := h.t;omega

lemma repel (hs : fan E v = {e,f,g}) (hg : ¬Disjoint g (verts C))
    (hx : x ∈ e) (hy : y ∈ f) : ¬Compatible B x y := by
  rintro ⟨T,hT,hx',hy'⟩
  refine h.deny hs hg ⟨_,hT,?_⟩
  intro l hl
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl
  · exact ⟨_,Finset.mem_inter.mpr ⟨hx,hx'⟩⟩
  exact ⟨_,Finset.mem_inter.mpr ⟨hy,hy'⟩⟩

lemma singleton_contact (he : e ∈ fan E v) (hb : ¬Disjoint e (verts B))
    (hc : ¬Disjoint e (verts C)) : ∃ x ∈ e, x ∈ verts C ∧ e ∩ verts C = {x} := by
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp hc
  obtain ⟨y,hy,hy'⟩ := Finset.not_disjoint_iff.mp hb
  have hnx : x ≠ v := fun hh => h.flip.away (hh ▸ hx')
  have hny : y ≠ v := fun hh => h.away (hh ▸ hy')
  have hn : x ≠ y := by rintro rfl; exact Finset.disjoint_left.mp h.disj hy' hx'
  have ht : ({x,y} : Finset α) ⊆ e.erase v :=
    Finset.insert_subset (Finset.mem_erase.mpr ⟨hnx,hx⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hny,hy⟩))
  have heq := Finset.eq_of_subset_of_card_le ht (by rw [h.two he,Finset.card_pair hn])
  refine ⟨x,hx,hx',Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr
    (Finset.mem_inter.mpr ⟨hx,hx'⟩))⟩
  intro z hz
  obtain ⟨hz,hz'⟩ := Finset.mem_inter.mp hz
  have hu : z ∈ e.erase v := Finset.mem_erase.mpr ⟨fun heq => h.flip.away (heq ▸ hz'),hz⟩
  rw [←heq,Finset.mem_insert] at hu
  exact Finset.mem_singleton.mpr (hu.resolve_right (fun hh =>
    Finset.disjoint_left.mp h.disj hy' ((Finset.mem_singleton.mp hh) ▸ hz')))

end Bicut
end Liu757

module

public import OPL.Liu757.Beyond

@[expose] public section

/-!
# The smallest side is a single ordinary triple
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


lemma low_contact (he : e ∈ fan E v) (hx : x ∈ e) (hb : x ∈ verts B)
    (hy : y ∈ e) (hl : deg E y = 2) : deg E x = 2 := by
  apply (h.high.degrees (verts_mono h.proper.1 hb)).resolve_right
  exact fun hh => h.no_outer_rim he hb hx ⟨hh,e,(mem_fan.mp he).1,hx,y,hy,hl⟩

lemma propagate (hp : ∀ x ∈ verts B, ¬Border E x) : ∀ x ∈ verts B, deg E x = 2 := by
  obtain ⟨e,he,hv,y,hy,hl⟩ := h.site.rim.2
  have hm := mem_fan.mpr ⟨he,hv⟩
  obtain ⟨u,hu,hu',_⟩ := h.single hm
  intro x hx
  apply h.piece.joined.spread (fun z => deg E z = 2) hu' hx _ (h.low_contact hm hu hu' hy hl)
  intro f hf a ha hd b hb
  apply (h.high.degrees (subset_verts (h.proper.1 hf) hb)).resolve_right
  exact fun hh => hp b (subset_verts hf hb) ⟨hh,f,h.proper.1 hf,hb,a,ha,hd⟩

lemma three_ports : (ports E B).card = 3 := by
  rw [h.left_ports,pos_left,Finset.sum_const_nat (m:=1) (fun e he => ?_),h.site.fan_size]
  obtain ⟨x,_,_,hx⟩ := h.single he
  rw [hx,Finset.card_singleton]

lemma tiny (hl : ∀ x ∈ verts B, deg E x = 2) : B.card = 1 := by
  have hp := pos_diff h.proper.1 (verts B)
  rw [regular_count E (verts B) hl,regular_size (E:=B) (j:=3)
    (fun e he => h.high.size (h.proper.1 he))] at hp
  have hs := h.three_ports
  unfold ports at hs
  have hk := h.piece.twice
  have hm := h.one
  unfold pot potOn at hm
  have := bill_lower O B
  have := Finset.card_pos.mpr h.piece.ne
  omega

lemma mono (hh : B.card = 1) : B ⊆ O := by
  obtain ⟨e,hb⟩ := Finset.card_eq_one.mp hh
  have hs := h.high.size (h.proper.1 (show e ∈ B by simp [hb]))
  have ht := h.piece.twice
  rw [hh] at ht
  have hm := h.one
  by_contra hn
  have := bill_extra hn
  have hc : (verts B).card = 3 := by simp [hb,verts,hs]
  unfold pot potOn at hm
  omega

lemma unique_contact (he : e ∈ fan E v) (hz : z ∈ verts C) (hze : z ∈ e) :
    deg (fan E v) z = 1 := by
  apply pendant_iff.mp
  refine ⟨e,he,hze,?_⟩
  intro f hf hz'
  by_contra hn
  exact h.flip.away (h.distinct hf he hn hz' hze ▸ hz)

lemma terminal (hl : ∀ x ∈ verts B, deg E x = 2) (he : e ∈ fan E v)
    (hz : z ∈ verts C) (hze : z ∈ e) : deg C z = 1 := by
  obtain ⟨x,hx,hx',_⟩ := h.single he
  have hn := h.flip.low_contact he hze hz hx (hl _ hx')
  have hh := deg_del_inc E {v} z
  rw [←h.sides,deg_union h.edges] at hh
  have h₁ := h.unique_contact he hz hze
  have h₂ := deg_pos hz
  unfold fan at h₁
  omega

lemma assemble (he : e ∈ fan E v) (hx : x ∈ e) (hb : x ∈ verts B)
    (hy : y ∈ e) (hc : y ∈ verts C) : e = {v,x,y} := by
  have hn : x ≠ y := by rintro rfl;exact Finset.disjoint_left.mp h.disj hb hc
  have hv : v ≠ x := by rintro rfl;exact h.away hb
  have hv' : v ≠ y := by rintro rfl;exact h.flip.away hc
  exact (Finset.eq_of_subset_of_card_le (Finset.insert_subset (mem_fan.mp he).2
    (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)))
    (by rw [h.high.size (mem_fan.mp he).1,Finset.card_insert_of_notMem
          (by simp [hv,hv']),Finset.card_pair hn])).symm

end Bicut
end Liu757


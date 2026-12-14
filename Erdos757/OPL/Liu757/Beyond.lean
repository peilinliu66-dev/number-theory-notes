module

public import OPL.Liu757.AllCross

@[expose] public section

/-!
# The opposite component remains on the far side of a second cut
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


lemma single (he : e ∈ fan E v) : ∃ x ∈ e, x ∈ verts B ∧ e ∩ verts B = {x} :=
  h.flip.singleton_contact he (h.cross he) (h.flip.cross he)

lemma sole (he : e ∈ fan E v) (hx : x ∈ e) (hx' : x ∈ verts B)
    (hy : y ∈ e) (hy' : y ∈ verts B) : x = y := by
  obtain ⟨z,_,_,hh⟩ := h.single he
  have hm (i : α) (hi : i ∈ e) (hi' : i ∈ verts B) : i = z :=
    Finset.mem_singleton.mp (hh ▸ Finset.mem_inter.mpr ⟨hi,hi'⟩ : i ∈ {z})
  exact (hm x hx hx').trans (hm y hy hy').symm

lemma contains (he : e ∈ E) (hv : v ∉ e) (hx : x ∈ e) (hx' : x ∈ verts B) : e ∈ B := by
  have hh : e ∈ del E {v} := mem_del.mpr ⟨he,by simpa using hv⟩
  rw [←h.sides] at hh
  exact (Finset.mem_union.mp hh).resolve_right
    (fun hc => Finset.disjoint_left.mp h.disj hx' (subset_verts hc hx))

lemma margin (hx : x ∈ verts B) : ∃ f ∈ fan E v, x ∉ f := by
  obtain ⟨e,f,g,hef,_,_,hs⟩ := Finset.card_eq_three.mp h.site.fan_size
  have he : e ∈ fan E v := by simp [hs]
  have hf : f ∈ fan E v := by simp [hs]
  by_cases h' : x ∈ e
  · exact ⟨f,hf,fun hy => h.away (h.distinct he hf hef h' hy ▸ hx)⟩
  exact ⟨e,he,h'⟩

lemma choose_right (hx : x ∈ verts B) (hr : Border E x) :
    ∃ D K, Bicut O E x D K ∧ v ∈ verts D := by
  obtain ⟨D,K,hs⟩ := Site.bicut (O:=O) ⟨h.high,hr⟩
  have hn : v ≠ x := fun hh => h.away (hh.symm ▸ hx)
  have hh : v ∈ verts D ∪ verts K :=
    hs.onto.symm ▸ Finset.mem_sdiff.mpr ⟨h.site.here,by simpa using hn⟩
  rcases Finset.mem_union.mp hh with hh|hh
  · exact ⟨_,_,hs,hh⟩
  exact ⟨_,_,hs.flip,hh⟩

lemma beyond (hx : x ∈ verts B) (hs : Bicut O E x D K) (hv : v ∈ verts D) :
    verts C ⊆ verts D := by
  obtain ⟨f,hf,hf'⟩ := h.margin hx
  obtain ⟨he,hve⟩ := mem_fan.mp hf
  have hh := hs.contains he hf' hve hv
  obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp (h.cross hf)
  intro y hy
  apply h.flip.piece.joined.spread (fun i => i ∈ verts D) hz' hy _ (subset_verts hh hz)
  intro e he i hi hi' j hj
  have hne : x ∉ e := fun hk => Finset.disjoint_left.mp h.disj hx (subset_verts he hk)
  exact subset_verts (hs.contains (h.flip.proper.1 he) hne hi hi') hj

lemma smaller (hx : x ∈ verts B) (hr : Border E x) :
    ∃ D K, Bicut O E x D K ∧ (verts K).card < (verts B).card := by
  obtain ⟨D,K,hs,hv⟩ := h.choose_right hx hr
  refine ⟨_,_,hs,Finset.card_lt_card ⟨?_,fun hk => hs.flip.away (hk hx)⟩⟩
  intro y hy
  have hy' := verts_mono hs.flip.proper.1 hy
  have hn : y ≠ v := by rintro rfl;exact Finset.disjoint_left.mp hs.disj hv hy
  have ht : y ∈ verts B ∪ verts C :=
    h.onto.symm ▸ Finset.mem_sdiff.mpr ⟨hy',by simpa using hn⟩
  exact (Finset.mem_union.mp ht).resolve_right
    (fun hC => Finset.disjoint_left.mp hs.disj (h.beyond hx hs hv hC) hy)

lemma no_outer_rim (he : e ∈ fan E v) (hx : x ∈ verts B) (hx' : x ∈ e) :
    ¬ Border E x := by
  intro hr
  obtain ⟨D,K,hs,hv⟩ := h.choose_right hx hr
  have hh : e ∈ fan E x := mem_fan.mpr ⟨(mem_fan.mp he).1,hx'⟩
  obtain ⟨y,hy,hy'⟩ := Finset.not_disjoint_iff.mp (hs.cross hh)
  have hn : y ≠ v := by rintro rfl;exact Finset.disjoint_left.mp hs.disj hv hy'
  rcases h.outside he hy hn with hb|hc
  · exact hs.flip.away (h.sole he hy hb hx' hx ▸ hy')
  exact Finset.disjoint_left.mp hs.disj (h.beyond hx hs hv hc) hy'

end Bicut

lemma Crest.smallest (h : Crest O E) :
    ∃ v B C, Bicut O E v B C ∧ ∀ x ∈ verts B, ¬Border E x := by
  classical
  have hex : ∃ n : ℕ, ∃ v B C, Bicut O E v B C ∧ (verts B).card = n := by
    obtain ⟨v,hv⟩ := h.border
    obtain ⟨B,C,hs⟩ := Site.bicut (O:=O) ⟨h,hv⟩
    exact ⟨_,v,B,C,hs,rfl⟩
  obtain ⟨v,B,C,hs,hb⟩ := Nat.find_spec hex
  refine ⟨v,B,C,hs,?_⟩
  intro x hx h'
  obtain ⟨D,K,hD,hm⟩ := hs.smaller hx h'
  exact (Nat.find_min' hex (show ∃ y F G, Bicut O E y F G ∧ (verts F).card = (verts K).card
    from ⟨_,_,_,hD.flip,rfl⟩)).not_gt (hm.trans_eq hb)

end Liu757

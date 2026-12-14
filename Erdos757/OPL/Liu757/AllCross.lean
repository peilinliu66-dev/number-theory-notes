module

public import OPL.Liu757.Spur

@[expose] public section

/-!
# Eliminating one- and two-crossing cuts simultaneously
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


lemma away_fan (hf : f ∈ fan E v) : f ∉ B :=
  fun hb => h.away (subset_verts hb (mem_fan.mp hf).2)

lemma spur_price (he : e ∈ fan E v) (hf : f ∈ fan E v) (hne : e ≠ f)
    (hd : Disjoint e (verts C)) (hz : f ∩ verts C = {z})
    (ht : ¬Can B {e,f}) :
    2 ≤ pot O (B ∪ {e,f}) ∧ (ports E (B ∪ {e,f})).card ≤ 4 := by
  have hd' : Disjoint B {e,f} := by
    rw [disjoint_comm];simp [h.away_fan he,h.away_fan hf]
  have hm : ({e,f} : Family α) ⊆ E ∩ O :=
    Finset.insert_subset (Finset.mem_inter.mpr ⟨(mem_fan.mp he).1,h.site.ordinary he⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨(mem_fan.mp hf).1,h.site.ordinary hf⟩))
  have hm' := Finset.union_subset h.proper.1 (hm.trans Finset.inter_subset_left)
  have hc : verts (B ∪ {e,f}) ⊆ insert z (insert v (verts B)) := by
    intro x hxx
    obtain ⟨a,ha,hx⟩ := mem_verts.mp hxx
    by_cases hn : x = v
    · simp [hn]
    rcases Finset.mem_union.mp ha with ha|ha
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (subset_verts ha hx))
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (h.only he hd (Finset.mem_erase.mpr ⟨hn,hx⟩)))
    rcases h.outside hf hx hn with hb|hc
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb)
    exact Finset.mem_insert.mpr (.inl
      (Finset.mem_singleton.mp (hz ▸ Finset.mem_inter.mpr ⟨hx,hc⟩ : x ∈ {z})))
  have hc' := (Finset.card_le_card hc).trans (Finset.card_insert_le ..)
  have hc'' := Finset.card_insert_le v (verts B)
  have hh := not_can (h.high.piece.clean.mono hm') ht
  have ho := h.one
  constructor
  · unfold pot potOn at *
    rw [bill_add _ hd',h.high.admiss.bill_ordinary hm,Finset.card_pair hne]
    omega
  apply le_trans (h.high.ports_mono Finset.subset_union_left hm' ?_) h.price.2.1
  rw [Finset.card_union_of_disjoint hd',Finset.card_pair hne];omega

set_option maxHeartbeats 1000000 in
theorem cross (he : e ∈ fan E v) : ¬Disjoint e (verts C) := by
  intro hd
  obtain ⟨f,g,hs,hef,heg,hfg,hb,hc,hg⟩ := h.order he hd
  have hf : f ∈ fan E v := by simp [hs]
  have hg' : g ∈ fan E v := by simp [hs]
  obtain ⟨z,hzf,hzc,hz⟩ := h.singleton_contact hf hb hc
  have hzv : z ≠ v := fun hh => h.flip.away (hh ▸ hzc)
  have hbf := h.deny hs hg
  obtain ⟨hp,hpt⟩ := h.spur_price he hf hef hd hz hbf
  let M := B ∪ {e,f}
  have hme : M ⊆ E := Finset.union_subset h.proper.1
    (Finset.insert_subset (mem_fan.mp he).1 (Finset.singleton_subset_iff.mpr (mem_fan.mp hf).1))
  have hmg : g ∉ M := by simp [M,h.away_fan hg',heg.symm,hfg.symm]
  have hlt : M ⊂ E := (Finset.ssubset_iff_of_subset hme).mpr ⟨g,(mem_fan.mp hg').1,hmg⟩
  have hm := h.high.piece.clean.mono hme
  obtain ⟨P,hr⟩ := hm.reduce
  have hneed : f ∈ total P := by
    by_contra hn
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (e.erase v).card by rw [h.two he];decide)
    obtain ⟨T,hT,ht⟩ := h.piece.crit.available h.piece.clean (h.only he hd hx)
    have hh : IsTransversal (total P) T := by
      intro l hl
      rcases Finset.mem_union.mp (hr.sub hl) with hk|hk
      · exact hT.1 _ hk
      have hl' : l = e := (Finset.mem_insert.mp hk).resolve_right
        (fun heq => hn ((Finset.mem_singleton.mp heq) ▸ hl))
      subst l;exact ⟨_,Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx).2,ht⟩⟩
    have hl := tau_le hh
    rw [hr.same,hT.2] at hl
    exact (not_can hm hbf).not_ge hl
  obtain ⟨A,hA,hfA⟩ := mem_total.mp hneed
  have hsub := (sub_total hA).trans hr.sub
  have hva := subset_verts hfA (mem_fan.mp hf).2
  have hn : ¬Disjoint (verts A) (verts B) := by
    intro hd';exact hb (hd'.mono_left (subset_verts hfA))
  refine h.high.sharp.spur h.high.toChallenge hlt hr hp hpt h.piece
    Finset.subset_union_left hA hn ?_ ?_
  · intro l hl hnb
    have hh := (Finset.mem_union.mp hl).resolve_left hnb
    apply Finset.not_disjoint_iff.mpr
    refine ⟨v,?_,hva⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl|rfl
    · exact (mem_fan.mp he).2
    exact (mem_fan.mp hf).2
  have hzA : Pendant A f z := by
    refine ⟨hfA,hzf,?_⟩
    intro l hl hzl
    rcases Finset.mem_union.mp (hsub hl) with hl|hl
    · exact False.elim (Finset.disjoint_left.mp h.disj (subset_verts hl hzl) hzc)
    exact Finset.mem_singleton.mp
      ((Finset.mem_insert.mp hl).resolve_left (by rintro rfl;exact Finset.disjoint_left.mp hd hzl hzc))
  obtain ⟨l,hl,hzl⟩ := mem_verts.mp hzc
  have hln : l ∉ A := fun ha => h.flip.away_fan hf (hzA.only ha hzl ▸ hl)
  have hot : (l,z) ∈ ports E A :=
    mem_ports.mpr ⟨Finset.mem_sdiff.mpr ⟨h.flip.proper.1 hl,hln⟩,hzA.here,hzl⟩
  have hot' : (g,v) ∈ ports E A :=
    mem_ports.mpr ⟨Finset.mem_sdiff.mpr ⟨(mem_fan.mp hg').1,fun hh => hmg (hsub hh)⟩,
      hva,(mem_fan.mp hg').2⟩
  exact fun hh => hzA.lonely (mem_fan.mp hf).2 hzv.symm
    (hh _ hot _ hot' (fun ha => hzv (congrArg Prod.snd ha)))

end Bicut
end Liu757

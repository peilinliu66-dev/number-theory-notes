module

public import OPL.Liu757.ThreeEyes

@[expose] public section

/-!
# Three contacts would permit the transverse bypass at the marked rail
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


lemma spokeSave (hb : (d.bar ∩ V).Nonempty) :
    ∃ T, Minimum D T ∧ IsTransversal d.spokes (V ∪ T) := by
  obtain ⟨i,hi⟩ := hb
  obtain ⟨hi,hv⟩ := Finset.mem_inter.mp hi
  simp only [Quay.bar,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · obtain ⟨T,ht,ha,hb⟩ := h.markPair d.twoYes d.threeYes
    refine ⟨T,ht,?_⟩
    intro g hg
    simp only [Quay.spokes,Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl|rfl|rfl
    · exact ⟨d.ρ 2,Finset.mem_inter.mpr ⟨by simp [Quay.sOne],Finset.mem_union_left _ hv⟩⟩
    · exact ⟨d.ρ 3,Finset.mem_inter.mpr ⟨by simp [Quay.sTwo],Finset.mem_union_right _ ha⟩⟩
    exact ⟨d.ρ 5,Finset.mem_inter.mpr ⟨by simp [Quay.sThree],Finset.mem_union_right _ hb⟩⟩
  · obtain ⟨T,ht,ha,hb⟩ := h.markPair d.oneYes d.threeYes
    refine ⟨T,ht,?_⟩
    intro g hg
    simp only [Quay.spokes,Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl|rfl|rfl
    · exact ⟨d.ρ 1,Finset.mem_inter.mpr ⟨by simp [Quay.sOne],Finset.mem_union_right _ ha⟩⟩
    · exact ⟨d.ρ 4,Finset.mem_inter.mpr ⟨by simp [Quay.sTwo],Finset.mem_union_left _ hv⟩⟩
    exact ⟨d.ρ 5,Finset.mem_inter.mpr ⟨by simp [Quay.sThree],Finset.mem_union_right _ hb⟩⟩
  obtain ⟨T,ht,ha,hb⟩ := h.markPair d.oneYes d.twoYes
  refine ⟨T,ht,?_⟩
  intro g hg
  simp only [Quay.spokes,Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl|rfl|rfl
  · exact ⟨d.ρ 1,Finset.mem_inter.mpr ⟨by simp [Quay.sOne],Finset.mem_union_right _ ha⟩⟩
  · exact ⟨d.ρ 3,Finset.mem_inter.mpr ⟨by simp [Quay.sTwo],Finset.mem_union_right _ hb⟩⟩
  exact ⟨d.ρ 6,Finset.mem_inter.mpr ⟨by simp [Quay.sThree],Finset.mem_union_left _ hv⟩⟩

lemma bypass (hb : (d.bar ∩ V).Nonempty) (hv : ∀ g ∈ d.E, g ∉ D → g ∉ d.spokes →
    (g ∩ V).Nonempty) (hk : V.card + τ D < τ d.E) : False := by
  obtain ⟨T,ht,hs⟩ := h.spokeSave hb
  have hc : IsTransversal d.E (V ∪ T) := by
    intro g hg
    by_cases hd : g ∈ D
    · exact enlarge ht.1 Finset.subset_union_right _ hd
    by_cases hp : g ∈ d.spokes
    · exact hs _ hp
    exact (hv _ hg hd hp).mono (Finset.inter_subset_inter (Finset.Subset.refl _)
      Finset.subset_union_left)
  exact hk.not_ge ((tau_le hc).trans ((Finset.card_union_le ..).trans_eq (by rw [ht.2])))

lemma fourEyes : 4 ≤ (ports d.E D).card := by
  by_contra! hn
  have he : ports d.E D = d.eyes :=
    (Finset.eq_of_subset_of_card_le (h.eyesIn.trans Finset.sdiff_subset)
      (by rw [d.eyeCard];omega)).symm
  have halt {g : Finset α} (hg : g ∈ d.E) (ho : g ∉ D) (hs : g ∉ d.spokes) :
      Disjoint g (verts D) := by
    by_contra hne
    obtain ⟨p,hp,rfl⟩ := port_at (Finset.mem_sdiff.mpr ⟨hg,ho⟩) hne
    rw [he] at hp
    exact hs (d.eyes_mem hp).1
  have hb : Disjoint d.bar (verts D) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hu' : u ∉ d.Z := Finset.disjoint_left.mp d.barOut hu
    have hh : ∃ g ∈ d.spokes, u ∈ g := by
      simp only [Quay.bar,Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl|rfl|rfl
      · exact ⟨d.sOne,by simp [Quay.spokes],by simp [Quay.sOne]⟩
      · exact ⟨d.sTwo,by simp [Quay.spokes],by simp [Quay.sTwo]⟩
      exact ⟨d.sThree,by simp [Quay.spokes],by simp [Quay.sThree]⟩
    obtain ⟨g,hg,hug⟩ := hh
    obtain ⟨hg,h0⟩ := mem_fan.mp (d.fanSpokes hg)
    have hp : (g,u) ∈ ports d.E D := mem_ports.mpr
      ⟨rejected_at h.picked (h.forbid hg h0),hv,hug⟩
    rw [he] at hp
    exact hu' (d.eyes_mem hp).2.1
  obtain ⟨V,hv,hk,_⟩ := d.ctx.piece.crit.saving d.ctx.piece.clean d.oneIn
  have ht {g : Finset α} (hg : g ∈ d.E) (hn : g ≠ d.sOne) (ho : Disjoint g (verts D)) :
      (g ∩ (V \ verts D)).Nonempty := by
    obtain ⟨i,hi⟩ := hv.1 _ (Finset.mem_erase.mpr ⟨hn,hg⟩)
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hi
    exact ⟨_,Finset.mem_inter.mpr ⟨hi,Finset.mem_sdiff.mpr ⟨hj,Finset.disjoint_left.mp ho hi⟩⟩⟩
  apply h.bypass (ht d.barIn (fun h => d.barNo (h.symm ▸ d.oneNo)) hb)
  · intro g hg ho hs
    exact ht hg (fun hh => hs (hh.symm ▸ (show d.sOne ∈ d.spokes from by simp [Quay.spokes])))
      (halt hg ho hs)
  have hsub : D ⊆ d.E.erase d.sOne := by
    intro g hg
    exact Finset.mem_erase.mpr ⟨fun hn => h.off (subset_verts hg (hn.symm ▸ d.oneNo)),h.sub hg⟩
  have := tau_le (hv.1.mono hsub).inter_verts
  have := Finset.card_sdiff_add_card_inter V (verts D)
  omega

end Ashore
end Liu757

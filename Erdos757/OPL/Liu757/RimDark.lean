module

public import OPL.Liu757.HubEscape

@[expose] public section

/-!
# The two low rows remaining at a hub cannot enter any intact block
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma Frame.lowInside (b : Frame α) (hx : x ∈ b.int) (hd : deg b.rows x ≤ 2) :
    ∃ e ∈ b.rows, x ∈ e ∧ e ⊆ b.int := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  have hm : ∀ t : Fin 3, ∀ i ∈ Block.interior, deg (Block.base t) i ≤ 2 →
      ∃ e ∈ Block.base t, i ∈ e ∧ e ⊆ Block.interior := by decide +kernel
  have hh : deg (Block.base b.t) i ≤ 2 := (print_deg b.inj (Block.base b.t) i).symm.le.trans hd
  obtain ⟨e,he,hie,hsub⟩ := hm b.t i hi hh
  exact ⟨_,Finset.mem_image_of_mem _ he, Finset.mem_image_of_mem _ hie,Finset.image_subset_image hsub⟩

lemma Intact.cuts (h : Intact O D I) (he : e ∈ D) (hx : x ∈ e) (hi : x ∈ I) :
    e ∈ O ∧ 2 ≤ (e ∩ I).card := by
  obtain ⟨b,hb,rfl⟩ := h.1.frame
  have hh : e ∈ b.rows := (hb.intact h.2) ▸ mem_inc.mpr ⟨he,Finset.not_disjoint_iff.mpr
    ⟨x,hx,hi⟩⟩
  exact ⟨(Finset.mem_inter.mp (hb hh)).2,b.weight hh⟩

lemma Quay.anchored [Infinite α] (d : Quay α) : fan d.E (d.ρ 0) = d.spokes := by
  symm
  refine Finset.eq_of_subset_of_card_le d.fanSpokes ?_
  rw [fan,inc_singleton,d.centre,d.spokeCard]

lemma Quay.radiant (d : Quay α) (he : e ∈ d.spokes) : ¬ Disjoint e d.Z := by
  simp only [Quay.spokes,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact Finset.not_disjoint_iff.mpr ⟨_,by simp [Quay.sOne],d.oneYes⟩
  · exact Finset.not_disjoint_iff.mpr ⟨_,by simp [Quay.sTwo],d.twoYes⟩
  exact Finset.not_disjoint_iff.mpr ⟨_,by simp [Quay.sThree],d.threeYes⟩

lemma Quay.hitSpoke (d : Quay α) (he : e ∈ d.spokes) (ho : e ≠ d.sOne) :
    e = d.sTwo ∨ e = d.sThree := by
  simpa [Quay.spokes,ho] using he

attribute [local irreducible] f7
namespace Ashore
set_option maxHeartbeats 1200000
variable {d : Quay α} (h : Ashore d (d.ρ 2) P D)
include h

lemma lostOne : d.sOne ∈ rejected d.E P := h.forbid d.oneIn (by simp [Quay.sOne])
lemma lostBar : d.bar ∈ rejected d.E P := h.forbid d.barIn (by simp [Quay.bar])
lemma kept (he : e ∈ d.spokes) (hh : e ∈ total P) : e ∈ D := by
  obtain ⟨u,hu,hz⟩ := Finset.not_disjoint_iff.mp (d.radiant he)
  exact h.own hh hu (subset_verts h.mark hz)

lemma keptHub [Infinite α] : d.ρ 0 ∈ verts D := by
  obtain ⟨f,hf,h0⟩ := mem_verts.mp (h.alive (d.here 0) (by simp [d.name]))
  have hg : f ∈ d.spokes := by
    rw [←d.anchored]
    exact mem_fan.mpr ⟨h.inside.sub hf,h0⟩
  exact subset_verts (h.kept hg hf) h0

lemma noGem [Infinite α] : excess d.Q D ≤ 2 := by
  apply (h.good _ h.picked).bound.resolve_right
  rintro ⟨hk,hl,_⟩
  exact h.gemOff (i:=2) rfl hk hl (d.actor 0) (by simp [d.mark,d.name]) h.keptHub

lemma darkZ (hi : Intact d.Q D I) : Disjoint d.Z I := by
  exact Finset.disjoint_left.mpr (fun _ hz hv => d.ctx.red (hi.cuts h.mark hz hv).1)

lemma darkHub [Infinite α] (hi : Intact d.Q D I) : d.ρ 0 ∉ I := by
  intro h0
  obtain ⟨b,hb,rfl⟩ := hi.1.frame
  have hs : insert d.sOne (fan b.rows (d.ρ 0)) ⊆ fan d.E (d.ρ 0) :=
    Finset.insert_subset (mem_fan.mpr ⟨d.oneIn,d.oneNo⟩)
      (fun _ he => mem_fan.mpr ⟨h.sub (hb.sub (mem_fan.mp he).1),(mem_fan.mp he).2⟩)
  have hn : d.sOne ∉ fan b.rows (d.ρ 0) := fun hf =>
    (Finset.mem_sdiff.mp (rejected_at h.picked h.lostOne)).2 (hb.sub (mem_fan.mp hf).1)
  have hc := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hn,fan,fan,inc_singleton,inc_singleton,d.centre] at hc
  obtain ⟨e,he,hx,hinside⟩ := b.lowInside h0 (by omega)
  apply d.radiant (e:=e)
  · rw [← d.anchored];exact mem_fan.mpr ⟨h.sub (hb.sub he),hx⟩
  exact (h.darkZ hi).symm.mono_left hinside

lemma darkTip [Infinite α] (hi : Intact d.Q D I) (hg : {d.ρ 0,u,v} ∈ D) (hu : u ∈ d.Z) : v ∉ I := by
  intro hv
  have hh := (hi.cuts hg (by simp : v ∈ ({d.ρ 0,u,v} : Finset α)) hv).2
  have hs : ({d.ρ 0,u,v} : Finset α) ∩ I ⊆ {v} := by
    intro i hi'
    obtain ⟨hi',hiv⟩ := Finset.mem_inter.mp hi'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi'
    rcases hi' with rfl|rfl|rfl
    · exact (h.darkHub hi hiv).elim
    · exact (Finset.disjoint_left.mp (h.darkZ hi) hu hiv).elim
    exact Finset.mem_singleton_self _
  have := Finset.card_le_card hs
  rw [Finset.card_singleton] at this
  omega

end Ashore
end Liu757

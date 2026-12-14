module

public import OPL.Liu757.DoubleStay

@[expose] public section

/-!
# No external ordinary link fits over the complete shadow opposite the common rail
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


private lemma shadowF7 : ∀ t ∈ f7, (∀ k ∈ t, deg f7 k = 2) → ∀ i : Fin 7, i ∉ t →
        ∀ j : Fin 7, j ∉ t → ∃ g ∈ f7, i ∈ g ∧ j ∈ g := by decide +kernel

attribute [local irreducible] f7 q8
lemma Marina.shadow (w : Marina O E Q Z A D) (hd : Figure O E D)
    (hu : u ∈ verts D) (hv : v ∈ verts D) (hu0 : u ∉ Z) (hv0 : v ∉ Z) :
    ∃ f ∈ D, u ∈ f ∧ v ∈ f := by
  rcases hd.toAvatar with ⟨φ,hi,rfl⟩|⟨φ,hi,rfl⟩
  · obtain ⟨t,ht,he⟩ := Finset.mem_image.mp w.onRight
    obtain ⟨i,rfl⟩ := embed_vertex hu
    obtain ⟨j,rfl⟩ := embed_vertex hv
    have hn : ∀ k ∈ t, deg f7 k = 2 := by
      intro k hk
      rw [← print_deg hi]
      exact (w.cubic (show φ k ∈ Z by rw [←he];exact Finset.mem_image_of_mem _ hk)).2.2
    have hc := shadowF7
    obtain ⟨g,hg,h1,h2⟩ := hc t ht hn i (fun h => hu0 (he ▸ Finset.mem_image_of_mem _ h))
      j (fun h => hv0 (he ▸ Finset.mem_image_of_mem _ h))
    exact ⟨_,Finset.mem_image_of_mem _ hg,Finset.mem_image_of_mem _ h1,
      Finset.mem_image_of_mem _ h2⟩
  exact (q8_iff.mp w.no_q8 _ hi hd.sub).elim


namespace Ashore
variable {d : Quay α} (h : Ashore d x P D)
include h

lemma another [Infinite α] {i : Fin 7} (hx : x = d.ρ i) (hk : pot d.Q D = 2)
    (hl : L d.Q D = 0) : Marina d.O d.E d.Q d.Z d.core D ∧ Figure d.O d.E D := by
  have hf := d.ctx.gem h.toAdmiral h.picked hk hl h.mark
  have hne : d.core ≠ D := fun heq => h.off (by rw [hx,←heq]; exact d.actor i)
  have h₀ : Figure d.O d.E d.core := d.ctx.first
  exact ⟨⟨d.ctx.toGlow,h₀,.inl hf,h₀.common hf d.ctx.toGlow hne⟩,hf⟩

lemma gemOff [Infinite α] {i : Fin 7} (hx : x = d.ρ i) (hk : pot d.Q D = 2)
    (hl : L d.Q D = 0) (hu : u ∈ verts d.core) (ho : u ∉ d.Z) : u ∉ verts D := by
  obtain ⟨hm,_⟩ := h.another hx hk hl
  intro hv
  exact ho (hm.pair.2 ▸ Finset.mem_inter.mpr ⟨hu,hv⟩)

lemma pairLive (hP : P = {D,F}) (he : e ∈ d.E) (hie : i ∈ e) (hne : i ≠ x) :
    i ∈ verts D ∨ i ∈ verts F := by
  have h1 := h.alive (subset_verts he hie) hne
  rw [hP,total_insert,total_singleton,verts_union] at h1
  exact Finset.mem_union.mp h1

lemma pairFee (hP : P = {D,F}) (hn : D ≠ F) : τ F + τ D < τ d.E := by
  have h1 := (h.pairEqs hn hP).2.1
  have h2 := (d.ctx.piece.crit.available d.ctx.piece.clean h.here).drop d.ctx.piece.clean
  have h3 := h.red.same
  omega

omit h in
lemma pairEdge (hP : P = {D,F}) (he : e ∈ d.E) (ho : e ∉ D) :
    e ∈ F ∨ e ∈ rejected d.E P := by
  by_cases ht : e ∈ total P
  · rw [hP,total_insert,total_singleton] at ht
    exact .inl ((Finset.mem_union.mp ht).resolve_left ho)
  exact .inr (Finset.mem_sdiff.mpr ⟨he,ht⟩)

end Ashore

namespace Ashore
variable {d : Quay α} (h : Ashore d (d.ρ 0) P D)
include h

lemma costlyGem [Infinite α] (hP : P = {D,F}) (hk : pot d.Q D = 2) (hl : L d.Q D = 0)
    (ho : rejected d.E P ⊆ d.Q) (hg : g ∈ rejected d.E P) (hn : g ∉ d.spokes) :
    ¬Disjoint g (verts F) := by
  intro hh
  have hi : g ∈ d.E ∩ d.O := Finset.mem_inter.mpr
    ⟨(Finset.mem_sdiff.mp hg).1,by rw [d.ctx.turn];exact Finset.mem_insert_of_mem (ho hg)⟩
  obtain ⟨hw,hf⟩ := h.another (i:=0) rfl hk hl
  have hnD := (Finset.mem_sdiff.mp (rejected_at h.picked hg)).2
  have hZ : Disjoint g d.Z := by
    by_contra hei
    have h0 := (Finset.mem_union.mp (hw.side (Finset.mem_inter.mp hi).1 hei)).resolve_right hnD
    rw [d.norm] at h0
    simp only [Quay.spokes,Finset.mem_insert,Finset.mem_singleton] at h0 hn
    rcases h0 with rfl|rfl|rfl|rfl|rfl
    · exact hn (Or.inl rfl)
    · exact hn (Or.inr (Or.inl rfl))
    · exact hn (Or.inr (Or.inr rfl))
    · exact hnD h.mark
    exact hei d.barOut
  have h1 : 1 < (g.erase (d.ρ 0)).card := by
    have := d.ctx.lin.card3 _ hi
    by_cases hj : d.ρ 0 ∈ g
    · have := Finset.card_erase_add_one hj;omega
    rw [Finset.erase_eq_of_notMem hj];omega
  obtain ⟨u,hu,v,hv,hne⟩ := Finset.one_lt_card.mp h1
  obtain ⟨hu0,hu⟩ := Finset.mem_erase.mp hu
  obtain ⟨hv0,hv⟩ := Finset.mem_erase.mp hv
  have hc {i : α} (hi' : i ∈ g) (hne' : i ≠ d.ρ 0) : i ∈ verts D :=
    (h.pairLive hP (Finset.mem_inter.mp hi).1 hi' hne').resolve_right
      (Finset.disjoint_left.mp hh hi')
  obtain ⟨f,hf,huf,hvf⟩ := hw.shadow hf (hc hu hu0) (hc hv hv0)
    (Finset.disjoint_left.mp hZ hu) (Finset.disjoint_left.mp hZ hv)
  exact hnD ((linear_eq d.ctx.lin hi (hw.enclosed hf) hu huf hv hvf hne).symm ▸ hf)

end Ashore
end Liu757

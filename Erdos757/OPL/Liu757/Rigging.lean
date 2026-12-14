module

public import OPL.Liu757.Ferries

@[expose] public section

/-!
# Both residual cases carry a single tight connected family
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma InQ.gapJoined (h : InQ A) (hb : B ⊆ A)
    (hs : (verts B).card ≤ B.card + 2) : Joined B := by
  intro F hf h₁ h₂ hh
  have ha := h.gap _ (hf.trans hb) h₁
  have hc := h.gap _ (Finset.sdiff_subset.trans hb) h₂
  have ht := Finset.card_sdiff_add_card_eq_card hf
  have hm := Finset.card_union_of_disjoint hh
  rw [←verts_union,Finset.union_sdiff_of_subset hf] at hm
  omega

lemma Marina.swap (h : Marina O E Q Z A B) (h' : Figure O E B) :
    Marina O E Q Z B A := ⟨h.toGlow,h',.inl h.first,h.pair.symm⟩

attribute [local irreducible] f7
lemma Marina.renumber (h : Marina O E Q Z A B) :
    ∃ φ : Fin 7 → α, Function.Injective φ ∧ A = printRows φ f7 ∧ Z = {φ 1,φ 3,φ 5} := by
  rcases h.first.toAvatar with ⟨φ,hi,rfl⟩|⟨φ,hi,rfl⟩
  · obtain ⟨t,ht,hz⟩ := Finset.mem_image.mp h.onLeft
    have hn : (0 : Fin 7) ∉ t := by
      intro ht'
      have hc := h.leftDeg (show φ 0 ∈ Z by rw [←hz]; exact Finset.mem_image_of_mem _ ht')
      rw [print_deg hi] at hc
      exact (by unfold f7;decide +kernel : deg f7 0 ≠ 2) hc
    have hv : t = {1,3,5} ∨ t = {2,4,6} := by
      simp only [f7,Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl|ht <;> first | exact ht | exact False.elim (hn (by simp))
    rcases hv with rfl|rfl
    · exact ⟨φ,hi,rfl,by simpa using hz.symm⟩
    let p := Dock.turnLeft
    refine ⟨φ ∘ p.π,hi.comp p.inj,?_,?_⟩
    · rw [←print_comp,p.keep]
    change Z = {φ 2,φ 6,φ 4}
    rw [←hz]
    ext i
    simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton]
    tauto
  exact (q8_iff.mp h.no_q8 _ hi h.first.sub).elim

namespace Quay
variable (d : Quay α) [Infinite α]

lemma circuitCase (hc : GapCircuit (d.E ∩ d.O) d.B) :
    verts d.cargo = d.lights ∧ 2 ≤ d.cargo.card ∧ (verts d.cargo).card = d.cargo.card+2 := by
  have h1 := Finset.card_sdiff_add_card_eq_card (subset_verts d.ctx.onRight)
  rw [d.ctx.lin.card3 _ (d.ctx.enclosed d.ctx.onRight)] at h1
  have h2 := inc_card_add_del d.B d.Z
  have := d.fourOff
  have := hc.low
  have := d.manyLights
  unfold lights at *
  have hne : d.cargo.Nonempty := Finset.card_pos.mp (by unfold cargo;omega)
  have hh := d.dock.board_fair.gap _ d.greenCargo hne
  have hk := Finset.card_le_card d.lit
  unfold cargo at hh hk
  unfold lights at hk
  have he : verts d.cargo = d.lights :=
    Finset.eq_of_subset_of_card_le d.lit (by unfold cargo lights;omega)
  refine ⟨he,?_,by unfold cargo;omega⟩
  by_contra! hn
  obtain ⟨U,hU⟩ := d.blueLeg 1 d.oneYes
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp (show d.cargo.card = 1 by
    have := Finset.card_pos.mpr hne;omega)
  have hg' : g ∈ d.cargo := by simp [hg]
  have hu := d.lightLeg hU d.oneYes
  rw [←he,hg,show verts {g} = g by simp [verts]] at hu
  have hm := d.ctx.lin.linear _ (d.oldIn hU d.oneYes) _ (d.ctx.enclosed (mem_del.mp hg').1)
    (fun h => Finset.disjoint_left.mp (mem_del.mp hg').2 (h ▸ hU.arm.tip) d.oneYes)
  have := (Finset.card_le_card (Finset.subset_inter (Finset.subset_insert _ U) hu)).trans hm
  rw [hU.two] at this;omega

end Quay
end Liu757

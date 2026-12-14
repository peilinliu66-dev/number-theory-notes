module

public import OPL.Liu757.Fishhook

@[expose] public section

/-!
# The remaining ordinary family behind the first obstruction
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Quay
variable (d : Quay α)

variable [Infinite α] {h i j : Fin 7}
attribute [local irreducible] f7

abbrev cargo := del d.B d.Z
abbrev lights := verts d.B \ d.Z

lemma greenCargo : d.cargo ⊆ d.dock.board := by
  intro e he
  obtain ⟨hb,hv⟩ := mem_del.mp he
  have he' := Finset.mem_inter.mp (d.ctx.enclosed hb)
  refine Finset.mem_inter.mpr ⟨mem_del.mpr ⟨he'.1,?_⟩,he'.2⟩
  exact Finset.disjoint_left.mpr fun x hx ha =>
    Finset.disjoint_left.mp hv hx (d.ctx.pair.2 ▸ Finset.mem_inter.mpr ⟨ha,subset_verts hb hx⟩)

lemma lit : verts d.cargo ⊆ d.lights := by
  intro y hy
  obtain ⟨g,hg,hi⟩ := mem_verts.mp hy
  exact Finset.mem_sdiff.mpr ⟨subset_verts (mem_del.mp hg).1 hi,
    Finset.disjoint_left.mp (mem_del.mp hg).2 hi⟩

lemma outsideLights (hx : x ∈ d.lights) : x ∉ verts d.dock.core :=
  fun ha => (Finset.mem_sdiff.mp hx).2 (d.ctx.pair.2 ▸
    Finset.mem_inter.mpr ⟨ha,(Finset.mem_sdiff.mp hx).1⟩)

lemma lightLeg (h : d.dock.Leg i U) (hx : d.ρ i ∈ d.Z) : U ⊆ d.lights := by
  intro y hy
  have hb := d.isBlue h.arm.edge h.arm.tip hx
  exact Finset.mem_sdiff.mpr ⟨subset_verts hb (Finset.mem_insert_of_mem hy),
    fun hz => Finset.disjoint_left.mp h.off hy (subset_verts d.ctx.onLeft hz)⟩

lemma oldIn (h : d.dock.Leg i U) (hx : d.ρ i ∈ d.Z) :
    insert (d.dock.ρ i) U ∈ d.E ∩ d.O :=
  d.ctx.enclosed (d.isBlue h.arm.edge h.arm.tip hx)

lemma blueSeparate (ha : d.dock.Leg i U) (hb : d.dock.Leg j V)
    (hi : d.ρ i ∈ d.Z) (hj : d.ρ j ∈ d.Z) (hn : i ≠ j) : U ≠ V := by
  intro h;subst V
  have h' := d.ctx.lin.linear _ (d.oldIn ha hi) _ (d.oldIn hb hj) (ha.dif hb hn)
  have := (Finset.card_le_card (Finset.subset_inter
    (Finset.subset_insert (d.dock.ρ i) U) (Finset.subset_insert (d.dock.ρ j) U))).trans h'
  rw [ha.two] at this;omega

lemma manyLights : 3 ≤ d.lights.card := by
  obtain ⟨U,h⟩ := d.blueLeg 1 d.oneYes
  obtain ⟨V,h'⟩ := d.blueLeg 3 d.twoYes
  by_contra! hn
  exact d.blueSeparate h h' d.oneYes d.twoYes (by decide)
    ((Finset.eq_of_subset_of_card_le (d.lightLeg h d.oneYes) (by rw [h.two];omega)).trans
      (Finset.eq_of_subset_of_card_le (d.lightLeg h' d.twoYes) (by rw [h'.two];omega)).symm)

lemma fourOff : (Inc d.B d.Z).card ≤ 4 := by
  let P := (Inc d.B d.Z).erase d.Z
  have hz := d.ctx.lin.card3 _ (d.ctx.enclosed d.ctx.onRight)
  have hne := Finset.card_pos.mp (show 0 < d.Z.card by omega)
  have hy : d.Z ∈ Inc d.B d.Z := mem_inc.mpr
    ⟨d.ctx.onRight,Finset.not_disjoint_iff.mpr (by obtain ⟨x,hx⟩ := hne;exact ⟨x,hx,hx⟩)⟩
  have hh := Finset.card_erase_add_one hy
  have hf : (pos (Inc d.B d.Z) d.Z).card = 6 := by
    rw [pos_inc,regular_count d.B d.Z (k:=2) (fun _ hv => (d.ctx.cubic hv).2.2),hz]
  rw [pos_left,←Finset.add_sum_erase _ _ hy,Finset.inter_self,hz] at hf
  have hs : P.card ≤ ∑ e ∈ P, (e ∩ d.Z).card := by
    calc
      P.card = ∑ _ ∈ P, (1 : ℕ) := by simp
      _ ≤ _ := by
        refine Finset.sum_le_sum fun e he => Finset.card_pos.mpr ?_
        exact Finset.not_disjoint_iff_nonempty_inter.mp (mem_inc.mp (Finset.mem_erase.mp he).2).2
  unfold P at hs
  omega

end Quay
end Liu757

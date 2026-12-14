module

public import OPL.Liu757.SecondShip

@[expose] public section

/-!
# A common station connects all three arms after the merger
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

lemma tightCargo : (verts d.cargo).card = d.cargo.card+2 := by
  rcases d.ctx.second with hf|hc
  · obtain ⟨s,U,hm⟩ := d.figureCase hf
    rw [hm.only,show verts {U} = U by simp [verts],d.ctx.lin.card3 _ (d.ctx.enclosed hm.inside)]
    simp
  exact (d.circuitCase hc).2.2

lemma train : Joined d.cargo :=
  d.dock.board_fair.gapJoined d.greenCargo d.tightCargo.le

lemma stopBy (h : d.dock.Leg i U) (hv : d.ρ i ∈ d.Z) :
    ∃ x ∈ U, x ∈ verts d.cargo := by
  have hs := d.lightLeg h hv
  rcases d.ctx.second with hf|hc
  · obtain ⟨s,V,hv⟩ := d.figureCase hf
    rw [hv.lights] at hs
    by_contra! hn
    have hi : U ⊆ {s} := by
      intro x hx
      exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp (hs hx)).resolve_right
        (fun h => hn _ hx (subset_verts hv.triple h)))
    have := Finset.card_le_card hi
    rw [h.two,Finset.card_singleton] at this;omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < U.card by rw [h.two];decide)
  exact ⟨x,hx,(d.circuitCase hc).1.symm ▸ hs hx⟩

lemma railTransfer (p : α → Prop) (hh : d.ρ i ∈ d.Z) (hh' : d.ρ j ∈ d.Z)
    (hs : ∀ g ∈ d.cargo, ∀ x ∈ g, p x → ∀ y ∈ g, p y)
    (ht : ∀ g ∈ d.dock.land, d.ρ i ∈ g → ∀ y ∈ g, p y)
    (hu : ∀ g ∈ d.dock.land, d.ρ j ∈ g → ∀ y ∈ g, p y → p (d.ρ j)) : p (d.ρ j) := by
  obtain ⟨U,hU⟩ := d.blueLeg i hh
  obtain ⟨V,hV⟩ := d.blueLeg j hh'
  obtain ⟨x,hx,hx'⟩ := d.stopBy hU hh
  obtain ⟨y,hy,hy'⟩ := d.stopBy hV hh'
  exact hu _ hV.arm.edge hV.arm.tip _ (Finset.mem_insert_of_mem hy)
    (d.train.spread p hx' hy' hs (ht _ hU.arm.edge hU.arm.tip _ (Finset.mem_insert_of_mem hx)))

lemma apartActors {i j : Fin 7} (hi : d.ρ i ∈ d.Z) (hn : i ≠ j)
    (he : e ∈ d.dock.land) (hx : d.ρ i ∈ e) : d.ρ j ∉ e :=
  fun hy => hn (d.inj (d.hook he hx hi hy (d.dock.loc j)))

lemma arms (he : Pendant d.dock.land e d.dock.point) (hf : Pendant d.dock.land f d.dock.t) :
    d.dock.Arms e f :=
  ⟨he,hf,fun hh => d.apartActors d.oneYes (by decide : (1 : Fin 7) ≠ 4) he.edge he.tip (hh ▸ hf.tip)⟩

lemma distance (ha : d.dock.Arms e f) : Disjoint e f := by
  by_contra hn
  obtain ⟨w,hw,hh⟩ := Finset.not_disjoint_iff.mp hn
  have hm : d.dock.Over e f w := ⟨ha,d.ctx.calm d.oneYes,hw,hh,d.loose⟩
  obtain ⟨W,hW⟩ := hm.border
  have hkey {j : Fin 7} (hz : d.ρ j ∈ d.Z) (notOne : j ≠ 1) (notFour : j ≠ 4)
      {g : Finset α} (hg : g ∈ d.dock.land) (hx : d.ρ j ∈ g) :
      g ∈ d.dock.keep e f := by
    refine Finset.mem_sdiff.mpr ⟨hg,?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl|rfl)
    · exact d.apartActors hz notOne hg hx ha.first.tip
    exact d.apartActors hz notFour hg hx ha.second.tip
  have ht : d.ρ 3 ∈ W := hW.top (by simp [Dock.top,dock])
  apply Finset.disjoint_left.mp hW.foot (show d.ρ 5 ∈ d.dock.foot by simp [Dock.foot,dock])
  apply d.railTransfer (· ∈ W) d.twoYes d.threeYes
  · intro g hg x hx hw y hy
    exact ((hW.sort _ (hm.sand_keep
      (Finset.mem_inter.mp (d.greenCargo hg)).1)).resolve_right
      (fun hh => Finset.disjoint_left.mp hh hx hw)) hy
  · intro g hg hx
    exact fun _ hi => ((hW.sort _ (hkey d.twoYes (by decide) (by decide) hg hx)).resolve_right
      (fun hh => Finset.disjoint_left.mp hh hx ht)) hi
  intro g hg hx y hy hwy
  exact ((hW.sort _ (hkey d.threeYes (by decide) (by decide) hg hx)).resolve_right
    (fun hh => Finset.disjoint_left.mp hh hy hwy)) hx

end Quay
end Liu757

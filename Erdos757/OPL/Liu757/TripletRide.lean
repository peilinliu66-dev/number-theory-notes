module

public import OPL.Liu757.DimLantern
public import OPL.Liu757.HighHarbor

@[expose] public section

/-!
# Full merger failure forces all six arms to be genuine ordinary triples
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

open Dock

lemma barrier (ha : d.dock.Arms e f) : ∃ H, d.dock.TideMark H := by
  have hh := d.draft ha
  have hl := Dock.direct_merge hh ha (d.distance ha)
    (fun {_} he ho {_} hx hu {_} hy hv => d.ordinaryHook he ho hx hu hy hv)
  obtain ⟨D,hD⟩ := hazard hl (fun h => d.noPay ha (hh.valid h))
  exact ⟨D,hD,hh⟩

lemma fourIn (hf : f ∈ d.dock.land) (hx : d.dock.ρ 4 ∈ f) : f ∈ d.O := by
  have hf' : Pendant d.dock.land f d.dock.t :=
    ⟨hf,hx,fun hg hx' => d.dock.peer (by decide) hg hx' hf hx⟩
  obtain ⟨U,hU⟩ := d.blueLeg 1 d.oneYes
  obtain ⟨W,hW⟩ := d.blueLeg 3 d.twoYes
  obtain ⟨D,hD⟩ := d.barrier (d.arms hU.arm hf')
  by_contra hn
  have ht := hD.showTip hU hf' hn
  have ho : ∀ g ∈ d.dock.land, d.ρ 2 ∈ g → g ∈ d.O := by
    intro g hg hx
    obtain ⟨hm,_⟩ := hD.lift (k:=2) (by decide) (by decide) hg hx ht (by simp [Dock.top])
    exact (hD.smooth.labels hg).mp (hD.sub hm)
  obtain ⟨V,hV⟩ := d.mint 2 (by decide) ho
  have hu := hD.smallRank hU hf' hn hV hW (d.inner hV hW)
  have hl := d.charged hU hV hW (Finset.mem_inter.mpr
    ⟨(Finset.mem_sdiff.mp hV.arm.edge).1,ho _ hV.arm.edge hV.arm.tip⟩)
  omega

lemma trueHue (hg : e ∈ d.dock.land) (hx : d.dock.ρ i ∈ e) : e ∈ d.O := by
  have hb : d.ρ i ∈ d.Z → e ∈ d.O :=
    fun hi => (Finset.mem_inter.mp (d.ctx.enclosed (d.isBlue hg hx hi))).2
  fin_cases i
  · exact (d.dock.no_hub hg hx).elim
  · exact hb d.oneYes
  · exact d.mirror.fourIn (by rw [d.mirror_eq,d.dock.rekey_land];exact hg) hx
  · exact hb d.twoYes
  · exact d.fourIn hg hx
  · exact hb d.threeYes
  exact d.rotate.fourIn (by rw [d.rotate_eq,d.dock.rekey_land];exact hg) hx

lemma six : ∃ U V W T I Z, d.dock.SixLegs U V W T I Z := by
  have hv : ∀ i : Fin 7, i ≠ 0 → ∃ S, d.dock.Leg i S :=
    fun i hi => d.mint i hi fun _ hg hx => d.trueHue (i:=i) hg hx
  obtain ⟨U,hU⟩ := hv 1 (by decide)
  obtain ⟨V,hV⟩ := hv 4 (by decide)
  obtain ⟨W,hW⟩ := hv 5 (by decide)
  obtain ⟨T,hT⟩ := hv 2 (by decide)
  obtain ⟨I,hI⟩ := hv 3 (by decide)
  obtain ⟨Z,hZ⟩ := hv 6 (by decide)
  refine ⟨U,V,W,T,I,Z,hU,hV,hW,hT,hI,hZ,?_⟩
  intro e he
  rw [d.dock.wireshore] at he
  rcases Finset.mem_union.mp he with hh|hh
  · exact d.dock.sub hh
  obtain ⟨j,_,hx⟩ := d.dock.wire_pre hh
  have hg := (mem_inc.mp hh).1
  exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hg).1,d.trueHue hg hx⟩

lemma outer (h1 : d.dock.Leg 1 U) (h2 : d.dock.Leg 2 V)
    (h3 : d.dock.Leg 3 W) (h4 : d.dock.Leg 4 T) : Crossed d.dock.board U V W T := by
  obtain ⟨D,hD⟩ := d.barrier (d.arms h1.arm h4.arm)
  exact hD.crossed ⟨h1,h2,h3,h4,d.farPair h1 h4,d.inner h2 h3⟩

end Quay
end Liu757

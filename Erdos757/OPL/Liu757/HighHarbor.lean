module

public import OPL.Liu757.Hangar

@[expose] public section

/-!
# A tall load on the other obstruction forbids an intact merge
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma Intact.heavy_row (hi : Intact O E I) (hz : z ∈ I) (hd : 3 ≤ deg E z)
    (he : e ∈ E) (hn : z ∉ e)
    (hx : x ∈ e) (hy : x ∈ I) (ht : ∀ v ∈ e, v ∈ I → 3 ≤ deg E v) : False := by
  obtain ⟨a,ha,rfl⟩ := hi.1.frame
  have hm : e ∈ a.rows := by
    rw [←ha.intact hi.2]
    exact mem_inc.mpr ⟨he,Finset.not_disjoint_iff.mpr ⟨_,hx,hy⟩⟩
  have hv := a.weight hm
  obtain ⟨u,hu,v,hv,hn'⟩ := Finset.one_lt_card.mp hv
  obtain ⟨he₁,hi₁⟩ := Finset.mem_inter.mp hu
  obtain ⟨he₂,hi₂⟩ := Finset.mem_inter.mp hv
  exact hi.two_tall hz hi₁ hi₂ (fun he => hn (he.symm ▸ he₁)) (fun he => hn (he.symm ▸ he₂))
    hn' hd (ht _ he₁ hi₁) (ht _ he₂ hi₂)

namespace Quay
variable (d : Quay α) [Infinite α]
attribute [local irreducible] f7

lemma preserved : d.cargo ⊆ d.dock.deck ∩ d.dock.seam := by
  intro g hg
  obtain ⟨hk,hl⟩ := Finset.mem_inter.mp (d.greenCargo hg)
  have hu := d.dock.sand_in hk
  have ht := d.dock.sand_eq hk
  exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g,hu,ht⟩),
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g,Finset.mem_inter.mpr ⟨hu,hl⟩,ht⟩)⟩

lemma stemGuard (hI : Intact d.dock.seam d.dock.deck I)
    (hs : Dock.Smooth d.dock) (ha : Admiss d.dock.seam d.dock.deck) : d.ρ 5 ∉ I := by
  obtain ⟨a,hA,rfl⟩ := hI.1.frame
  intro hx
  have hm := Dock.Claim.rim (hs.refit ha).toHeads hA hx (d.dock.loc 5)
  simp [Dock.top,dock,d.name] at hm

lemma notLight (hs : Dock.Smooth d.dock) (ha : Admiss d.dock.seam d.dock.deck)
    (hI : Intact d.dock.seam d.dock.deck I)
    (hz : d.dock.point ∈ I) (hd : 3 ≤ deg d.dock.deck d.dock.point) :
    Disjoint d.lights I := by
  rcases d.ctx.second with hf|hc
  · obtain ⟨s,V,hm⟩ := d.figureCase hf
    have ht : ∀ x ∈ d.lights, 3 ≤ deg d.dock.deck x := by
      intro x hx
      have hb := hs.voyage.external _ (d.outsideLights hx)
      rw [show deg (∅:Family α) x = 0 by simp [deg],Nat.add_zero] at hb
      exact (hm.height _ hx).trans hb
    have hp : d.dock.point ∉ d.lights := fun hh => d.outsideLights hh (d.dock.loc 1)
    apply Finset.disjoint_left.mpr
    intro x hx hxi
    rw [hm.lights] at hx
    rcases Finset.mem_insert.mp hx with rfl|hh
    · obtain ⟨W,hW⟩ := d.blueLeg 5 d.threeYes
      have hv := hm.through hW d.threeYes
      have hg : insert (d.dock.ρ 5) W ∈ d.dock.deck := by
        have hb := Finset.mem_union_right d.dock.fixed
          (Finset.mem_image_of_mem d.dock.close hW.arm.edge)
        rw [hW.map,show Masts.hinge 5 = 5 by decide] at hb;exact hb
      apply hI.heavy_row hz hd hg _ (Finset.mem_insert_of_mem hv) hxi
      · intro y hy hi
        apply ht
        exact d.lightLeg hW d.threeYes
          ((Finset.mem_insert.mp hy).resolve_left (fun h => d.stemGuard hI hs ha (by subst y;exact hi)))
      simp [Dock.point,(hW.avoids 1)]
    exact hI.heavy_row hz hd (Finset.mem_inter.mp (d.preserved hm.triple)).1
      (fun h => hp (hm.lights.symm ▸ Finset.mem_insert_of_mem h)) hh hxi
      (fun y hy _ => ht y (by rw [hm.lights];exact Finset.mem_insert_of_mem hy))
  obtain ⟨hl,hu,ht⟩ := d.circuitCase hc
  rw [←hl]
  exact hI.avoids_tight ha d.preserved ht.le hu

lemma noPay (h : d.dock.Arms e f) : ¬ Admiss d.dock.seam d.dock.deck := by
  intro ha
  have hs := d.draft h
  obtain ⟨I,hI,hz,_,_,⟨i,he,hi,hn⟩,_⟩ := h.two_row hs ha (d.few hs ha)
  have hl : i ∈ d.lights := Finset.mem_sdiff.mpr
    ⟨subset_verts (d.isBlue h.first.edge h.first.tip d.oneYes) he,
      fun hx => hn (subset_verts d.ctx.onLeft hx)⟩
  exact Finset.disjoint_left.mp (d.notLight hs ha hI hz (h.pt_high hs)) hl hi

end Quay
end Liu757

module

public import OPL.Liu757.LevelPier

@[expose] public section

/-!
# Ordinary and marked contacts of a shared obstruction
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

variable [Infinite α]
attribute [local irreducible] f7

lemma isBlue (he : e ∈ d.dock.land) (hx : x ∈ e) (hxz : x ∈ d.Z) : e ∈ d.B :=
  (Finset.mem_union.mp (d.ctx.side (Finset.mem_sdiff.mp he).1
    (Finset.not_disjoint_iff.mpr ⟨_,hx,hxz⟩))).resolve_left (Finset.mem_sdiff.mp he).2

lemma hook (he : e ∈ d.dock.land) (hx : x ∈ e) (hxz : x ∈ d.Z)
    (hy : y ∈ e) (hya : y ∈ verts d.dock.core) : x = y := by
  have hb := d.isBlue he hx hxz
  have hyz : y ∈ d.Z := d.ctx.pair.2 ▸ Finset.mem_inter.mpr ⟨hya,subset_verts hb hy⟩
  by_contra hn
  exact (Finset.mem_sdiff.mp he).2 ((linear_eq d.ctx.lin (d.ctx.enclosed hb)
    (d.ctx.enclosed d.ctx.onRight) hx hxz hy hyz hn).symm ▸ d.ctx.onLeft)

lemma redNames (hc : x ∈ verts d.dock.core) (hh : x ≠ d.ρ 0) (hz : x ∉ d.Z) : x ∈ d.bar := by
  rw [d.dock.names] at hc
  obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hc
  change d.ρ n ≠ d.ρ 0 at hh
  change d.ρ n ∉ d.Z at hz
  change d.ρ n ∈ d.bar
  fin_cases n <;> simp [d.mark,bar,d.name] at hh hz ⊢

lemma ordinaryHook (he : e ∈ d.dock.land) (ho : e ∈ d.O)
    (hx : x ∈ e) (hc : x ∈ verts d.dock.core)
    (hy : y ∈ e) (ha : y ∈ verts d.dock.core) : x = y := by
  by_cases h : x ∈ d.Z
  · exact d.hook he hx h hy ha
  by_cases h' : y ∈ d.Z
  · exact (d.hook he hy h' hx hc).symm
  have hu := d.redNames hc (fun hh => d.dock.no_hub he (by subst x;exact hx)) h
  have hv := d.redNames ha (fun hh => d.dock.no_hub he (by subst y;exact hy)) h'
  have hb : d.bar ∈ d.dock.core := by change d.bar ∈ d.core;rw [d.norm];simp
  by_contra hn
  have hg := linear_eq d.ctx.lin (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp he).1,ho⟩)
    (d.dock.sub hb) hx hu hy hv hn
  exact (Finset.mem_sdiff.mp he).2 (hg.symm ▸ hb)

lemma lone (i : Fin 7) (hi : d.ρ i ∈ d.Z) : d.dock.BareAt i := by
  intro g hg hx j hj
  exact d.inj ((d.hook hg hx hi hj (d.dock.loc _)).symm)

lemma mint (k : Fin 7) (hk : k ≠ 0) (ho : ∀ g ∈ d.dock.land, d.ρ k ∈ g → g ∈ d.O) :
    ∃ U, d.dock.Leg k U := by
  obtain ⟨g,hg⟩ := d.dock.root hk
  have he := ho _ hg.edge hg.tip
  have hh := d.ctx.lin.card3 _ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hg.edge).1,he⟩)
  refine ⟨g.erase (d.dock.ρ k),?_,?_,?_⟩
  · have := Finset.card_erase_add_one hg.tip;omega
  · apply Finset.disjoint_left.mpr
    intro i hi hv
    obtain ⟨hn,hi⟩ := Finset.mem_erase.mp hi
    exact hn (d.ordinaryHook hg.edge he hi hv hg.tip (d.dock.loc k))
  rw [Finset.insert_erase hg.tip];exact hg

lemma blueLeg (k : Fin 7) (hk : d.ρ k ∈ d.Z) : ∃ U, d.dock.Leg k U := by
  apply d.mint
  · rintro rfl; simp [d.mark,d.name] at hk
  exact fun _ he hx => (Finset.mem_inter.mp (d.ctx.enclosed (d.isBlue he hx hk))).2

lemma farBlue (he : e ∈ d.dock.land) (hx : x ∈ e) (hz : x ∈ d.Z) (hy : y ∈ e)
    (hn : y ≠ x) : y ∉ verts d.dock.core :=
  fun ha => hn (d.hook he hx hz hy ha).symm

lemma loose : d.dock.Unlinked := by
  intro g hg hx hy
  exact (d.name 3 2).mp (d.hook (Finset.mem_inter.mp hg).1 hy d.twoYes hx (d.dock.loc 2)) |>
    (by decide : (3 : Fin 7) ≠ 2)

end Quay
end Liu757

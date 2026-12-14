module

public import OPL.Liu757.CutGem

@[expose] public section

/-!
# Prescribing two common vertices on a single component after a degree-four deletion
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma Packing.chip (h : Packing P) (hd : D ∈ P) (ht : Minimum (total P) T) :
    Minimum D (T ∩ verts D) := by
  obtain ⟨V,hv⟩ := (h.piece _ hd).clean.opt
  refine optimal (ht.1.mono (sub_total hd)).inter_verts ?_
  have hs : T ∩ verts D ∩ verts (total P \ D) ⊆ V := by
    intro u hu
    obtain ⟨hu,hu'⟩ := Finset.mem_inter.mp hu
    obtain ⟨g,hg,hgu⟩ := mem_verts.mp hu'
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp hg
    obtain ⟨F,hf,hF⟩ := mem_total.mp ht
    have hne : D ≠ F := fun he => hn (he.symm ▸ hF)
    exact (Finset.disjoint_left.mp (h.disj hd hf hne) (Finset.mem_inter.mp hu).2
      (subset_verts hF hgu)).elim
  have hh := (tau_le (repack_cover (ht.1.mono Finset.sdiff_subset) hv.1 hs)).trans
    (Finset.card_union_le ..)
  have := Finset.card_sdiff_add_card_inter T (verts D)
  have := ht.2
  have := hv.2
  omega

lemma Marina.tripleMinimum (w : Marina O E Q Z A B) (hu : u ∈ Z) (hv : v ∈ Z)
    (hx : x ∈ verts E) (hn : x ∉ Z) :
    ∃ T, Minimum E T ∧ x ∈ T ∧ u ∈ T ∧ v ∈ T := by
  have hc := w.calm hu
  have hv' := subset_verts w.mark hv
  have hx' : x ∈ verts (del E {u}) := by
    rw [hc.full.2.1]
    exact Finset.mem_sdiff.mpr ⟨hx,fun hh => hn ((Finset.mem_singleton.mp hh).symm ▸ hu)⟩
  let i := if v = u then x else v
  have hi : i ∈ verts (del E {u}) := by
    dsimp [i];split_ifs with he
    · exact hx'
    rw [hc.full.2.1]
    exact Finset.mem_sdiff.mpr ⟨hv',by simpa⟩
  obtain ⟨R,hR,hxR,hiR⟩ := hc.pc _ hx' _ hi
  have hcost := (w.piece.crit.available w.piece.clean (subset_verts w.mark hu)).drop w.piece.clean
  refine ⟨R ∪ {u},optimal hR.1.of_del ((Finset.card_union_le ..).trans ?_),
    Finset.mem_union_left _ hxR,by simp,?_⟩
  · rw [hR.2, Finset.card_singleton, hcost]
  by_cases hvu : v = u
  · simp [hvu]
  exact Finset.mem_union_left _ (by simpa [i,hvu] using hiR)

lemma Marina.markPair (w : Marina O E Q Z A B) (h : Admiral Q E P x)
    (hd : D ∈ P) (hz : Z ∈ D) (hn : x ∉ Z) (hu : u ∈ Z) (hv : v ∈ Z) :
    Compatible D u v := by
  obtain ⟨T,ht,hx,hu',hv'⟩ := w.tripleMinimum hu hv h.here hn
  have hhd : Minimum (total P) (T.erase x) := by
    refine optimal ?_ ?_
    · intro g hg
      obtain ⟨hg,h0⟩ := mem_del.mp (h.red.sub hg)
      obtain ⟨i,hi⟩ := ht.1 g hg
      obtain ⟨hi,hi'⟩ := Finset.mem_inter.mp hi
      exact ⟨i,Finset.mem_inter.mpr ⟨hi,Finset.mem_erase.mpr
        ⟨fun h => Finset.disjoint_singleton_right.mp h0 (h ▸ hi),hi'⟩⟩⟩
    have := Finset.card_erase_add_one hx
    have := h.save
    have := ht.2
    omega
  exact ⟨_,h.pack.chip hd hhd,
    Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hu),hu'⟩,subset_verts hz hu⟩,
    Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hv),hv'⟩,subset_verts hz hv⟩⟩

structure Ashore (d : Quay α) (x : α) (P : Collection α) (D : Family α) : Prop
    extends Admiral d.Q d.E P x where
  far : x ∉ d.Z
  picked : D ∈ P
  mark : d.Z ∈ D

namespace Quay
variable (d : Quay α)

lemma reduce (hx : x ∈ verts d.E) (hn : x ∉ d.Z) (hc : deg d.E x = 4) :
    ∃ P D, Ashore d x P D := by
  obtain ⟨P,hr⟩ := (d.ctx.piece.clean.mono (del_subset d.E {x})).reduce
  have ha : Admiral d.Q d.E P x := ⟨d.ctx.old_point hx hr,hc⟩
  obtain ⟨D,hd,hz⟩ := mem_total.mp (ha.keep d.ctx.toGlow.mark d.ctx.red hn)
  exact ⟨P,D,ha,hn,hd,hz⟩

end Quay

namespace Ashore
variable {d : Quay α} (h : Ashore d x P D)
include h

lemma sub : D ⊆ d.E := (h.inside _ h.picked).1
lemma off : x ∉ verts D := fun hh => Finset.disjoint_right.mp h.dis
  (Finset.mem_singleton_self x) (verts_mono (sub_total h.picked) hh)
lemma forbid (he : e ∈ d.E) (hx : x ∈ e) : e ∈ rejected d.E P :=
  h.incident (mem_fan.mpr ⟨he,hx⟩)
lemma own (he : e ∈ total P) (hi : i ∈ e) (hv : i ∈ verts D) : e ∈ D := by
  obtain ⟨F,hf,hF⟩ := mem_total.mp he
  by_cases hh : F = D
  · exact hh ▸ hF
  exact (Finset.disjoint_left.mp (h.pack.disj hf h.picked hh) (subset_verts hF hi) hv).elim

lemma markPair (hu : u ∈ d.Z) (hv : v ∈ d.Z) : Compatible D u v :=
  d.ctx.markPair h.toAdmiral h.picked h.mark h.far hu hv

end Ashore
end Liu757

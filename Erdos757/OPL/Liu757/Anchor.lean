module

public import OPL.Liu757.Transit

@[expose] public section

/-!
# Relabelling the uncut arms
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

abbrev close (d : Dock α) (e : Finset α) := e.image d.collapse
abbrev kit (d : Dock α) := d.land.image d.close
abbrev seam (d : Dock α) := d.fixed ∪ (d.land ∩ d.O).image d.close
abbrev deck (d : Dock α) := d.made d.kit
abbrev sand (d : Dock α) := del d.E (verts d.core)

lemma diff (d : Dock α) : d.point ≠ d.t := d.nodup (by decide)
lemma nameless (d : Dock α) (e : Finset α) : d.t ∉ d.close e := by
  intro hh
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hh
  change (if u = d.t then d.point else u) = d.t at he
  split at he
  · exact d.diff he
  contradiction

lemma into (d : Dock α) (hx : x ∈ e) (ht : x ≠ d.t) : x ∈ d.close e :=
  Finset.mem_image.mpr ⟨x,hx,fuse_other ht⟩

lemma fetch (d : Dock α) (hx : x ∈ d.close e) (hp : x ≠ d.point) : x ∈ e := by
  obtain ⟨u,hu,hh⟩ := Finset.mem_image.mp hx
  by_cases hn : u = d.t
  · subst u;rw [collapse,t,fuse_apply] at hh;exact (hp hh.symm).elim
  rw [collapse,fuse_other hn] at hh;exact hh ▸ hu

lemma internal_image (d : Dock α) (_hx : x ∈ e) (hc : x ∈ verts d.core) :
    d.collapse x ∈ verts d.core := by
  by_cases ht : x = d.t
  · subst x;rw [collapse,t,fuse_apply];exact d.loc 1
  rw [collapse,fuse_other ht];exact hc

lemma sand_in (d : Dock α) (he : e ∈ d.sand) : e ∈ d.land := by
  obtain ⟨he,hn⟩ := mem_del.mp he
  obtain ⟨i,hi⟩ := d.src.piece.clean e he
  exact Finset.mem_sdiff.mpr ⟨he,fun he => Finset.disjoint_left.mp hn hi (subset_verts he hi)⟩

lemma sand_eq (d : Dock α) (he : e ∈ d.sand) : d.close e = e :=
  fuse_same (fun h => Finset.disjoint_left.mp (mem_del.mp he).2 h (d.loc 4))

lemma sand_pure (d : Dock α) (hh : d.close e ∈ d.sand) : d.close e = e := by
  apply fuse_same
  intro ht
  exact Finset.disjoint_left.mp (mem_del.mp hh).2
    (Finset.mem_image_of_mem d.collapse ht) (d.internal_image ht (d.loc 4))

lemma cut (d : Dock α) : d.sand ⊂ d.E := by
  refine (Finset.ssubset_iff_of_subset (del_subset ..)).mpr ⟨_,d.src.mark,?_⟩
  intro hz
  obtain ⟨x,hx⟩ := d.src.piece.clean _ d.src.mark
  exact Finset.disjoint_left.mp (mem_del.mp hz).2 hx (subset_verts (d.figure.mark d.src) hx)

lemma dry (d : Dock α) (hv : v ∉ verts d.core) : deg d.land v = deg d.E v := by
  have hg := deg_split d.inside v
  have hz : deg d.core v = 0 := by
    exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr (fun e he => hv
      (subset_verts (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2)))
  rw [hz,Nat.zero_add] at hg;exact hg

lemma solo (d : Dock α) (hv : v ∈ verts d.core) : deg d.land v ≤ 1 := by
  rw [d.names] at hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  by_cases hh : i = 0
  · subst i
    apply Finset.card_le_one.mpr
    intro e he
    exact (d.no_hub (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2).elim
  exact (d.one hh).le

structure Smooth (d : Dock α) : Prop where
  off : ∀ e ∈ d.land, d.point ∈ e → d.t ∉ e
  new : ∀ e ∈ d.land, d.close e ≠ d.top
  inj : Set.InjOn d.close (d.land : Set (Finset α))

end Dock
end Liu757

module

public import OPL.Liu757.EvenKeel

@[expose] public section

/-!
# The ordinary identification as an actual changed family
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

namespace Smooth
variable (h : Smooth d)
include h

lemma voyage : Voyage d.O d.E d.seam d.deck d.core ∅ d.fixed d.close ∅ := by
  refine ⟨d.src.sharp,d.cut,?_,?_,?_,?_,fun _ he _ _ hf _ ha => h.inj he hf ha,?_⟩
  · intro e he
    have hh := h.labels (d.sand_in he)
    rw [d.sand_eq he] at hh;exact hh
  · intro e he _
    rw [deck,h.transit.left]
    exact Finset.mem_image_of_mem _ he
  · intro e _ _ i hi hx
    exact d.into hi (fun ht => hx (ht.symm ▸ d.loc 4))
  · intro e _ _ he
    exact d.sand_pure he
  intro i hi
  rw [← d.dry hi]
  have he := (h.preserve (x:=i) (fun hi' => hi (hi'.symm ▸ d.loc 4))).trans
    (deg_subset (show d.kit ⊆ d.deck from Finset.subset_union_right) i)
  omega

lemma inverse (he : e ∈ d.land) (ht : d.t ∈ e) :
    (d.close e).image (Equiv.swap d.point d.t) = e := by
  rw [close,Finset.image_image]
  refine (Finset.image_congr (g:=id) ?_).trans Finset.image_id
  intro i hi
  rw [Function.comp_apply]
  by_cases hi' : i = d.t
  · subst i;rw [collapse,t,fuse_apply]; exact Equiv.swap_apply_left ..
  have hp : i ≠ d.point := fun hh => h.off _ he (hh ▸ hi) ht
  rw [collapse,fuse_other hi'];exact Equiv.swap_apply_of_ne_of_ne hp hi'

lemma refit (ha : Admiss d.seam d.deck) : Refit d d.E d.seam d.deck ∅ d.close ∅ 0 := by
  refine h.transit.refit ha h.voyage (Finset.Subset.refl _) (by decide)
    (by simp) (fun U => by simp [pos]) ?_ ?_ (fun h => by contradiction)
  · intro f hf hg
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
    have ho := (h.labels he).mp hg
    have hh : e ∈ d.E ∩ d.O := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp he).1,ho⟩
    by_cases ht : d.t ∈ e
    · right
      refine ⟨Finset.mem_image.mpr ⟨d.t,ht,fuse_apply ..⟩,?_⟩
      rw [h.inverse he ht];exact hh
    left;rw [close,collapse,fuse_same ht]; exact hh
  intro f hf hn hd
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
  apply hn; apply mem_del.mpr
  refine ⟨?_,hd⟩
  have ht : d.t ∉ e := fun hh => Finset.disjoint_left.mp hd
    (Finset.mem_image_of_mem d.collapse hh) (d.internal_image hh (d.loc 4))
  rw [close,collapse,fuse_same ht];exact (Finset.mem_sdiff.mp he).1

lemma vault (ha : Admiss d.seam d.deck) :
    (d.rack d.E d.seam d.deck ∅ d.close ∅ 0).Sound := (h.refit ha).sound
end Smooth
end Dock
end Liu757

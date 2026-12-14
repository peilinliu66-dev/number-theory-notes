module

public import OPL.Liu757.Nip

@[expose] public section

/-!
# The only extra debt of the replacement beyond the opposite leg is the missing third entry
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace Fleet
variable (p : Fleet α)
open Dock
attribute [local irreducible] f7


variable {C : Family α} {n : Fin 7}


namespace Nip
variable {p : Fleet α} {w : α} (h : p.Nip x y w)
local notation "B₁" => p.inset x y w
local notation "M₁" => p.across B₁
include h


lemma move : M₁ = insert {x,y} (p.mid.erase {x,y,w}) := by
  ext g
  simp only [across,inset,p.unroll,Finset.mem_union,Finset.mem_insert,Finset.mem_erase]
  have := h.fresh
  grind

lemma change : deg p.mid i = deg M₁ i + deg {{w}} i := by
  have hmem : {x,y,w} ∈ p.mid := Finset.mem_insert_of_mem (Finset.mem_union_right _ h.old)
  have hn : {x,y} ∉ p.mid.erase {x,y,w} := fun hh => p.emptyRoad h.sub (Finset.mem_of_mem_erase hh)
  have hk := deg_union (show Disjoint ({{x,y,w}} : Family α) (p.mid.erase {x,y,w}) by simp) i
  have hx := deg_union (show Disjoint ({{x,y}} : Family α) (p.mid.erase {x,y,w}) by simp [hn]) i
  rw [Finset.singleton_union,Finset.insert_erase hmem] at hk
  rw [Finset.singleton_union,←h.move] at hx
  have hd : deg {{x,y,w}} i = deg ({{x,y}} : Family α) i + deg {{w}} i := by
    simp only [deg_single,Finset.mem_insert,Finset.mem_singleton]
    have := h.wt;have := h.wy
    split_ifs <;> grind
  omega

lemma covered : verts B₁ ⊆ verts p.d.sand := by
  intro i hi
  obtain ⟨g,hg,hi⟩ := mem_verts.mp hi
  rcases Finset.mem_insert.mp hg with rfl|hg
  · exact p.tips_sand (h.sub hi)
  exact subset_verts (Finset.mem_of_mem_erase hg) hi

lemma gain : p.Gain B₁ p.d.board {x,y} := by
  refine ⟨⟨p.initial.off.mono_left h.covered,p.initial.ordinary,?_,h.new,
    h.covered.trans p.initial.subset,?_,p.initial.old,p.initial.clean,p.initial.lin⟩,
    h.keep,h.sub,h.cover,h.billpair.le,fun _ => ⟨h.two,h.cleanPair⟩⟩
  · intro g hg
    exact Finset.mem_insert.mpr ((Finset.mem_insert.mp hg).imp_right Finset.mem_of_mem_erase)
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl|hg
    · rw [h.two];decide
    exact p.initial.sizes _ (Finset.mem_of_mem_erase hg)
end Nip

end Fleet
end Liu757


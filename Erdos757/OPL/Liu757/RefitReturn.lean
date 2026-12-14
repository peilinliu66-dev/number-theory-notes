module

public import OPL.Liu757.RefitCoast

@[expose] public section

/-!
# Every surviving old exterior row is in the unique component through the new triple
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


namespace Refit
variable {p : Fleet α} (h : p.Refit f)
local notation "B₁" => insert f p.d.sand
local notation "C₁" => insert f p.d.board
local notation "M₁" => p.across B₁
include h


lemma beach (hr : Reduces M₁ P) (hd : D ∈ P) (hf : f ∈ D)
    (he : e ∈ p.d.crowd) (hx : i ∈ e) (hi : i ∉ verts p.d.core) : i ∈ verts D := by
  apply h.names hr hd hf
  obtain ⟨j,hj,hx,_⟩ := p.legs.named he hx hi
  fin_cases j
  · exact ((show (0:Fin 7) ∉ six by decide) hj).elim
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ hx)
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)

lemma sandKept (hr : Reduces M₁ P) (hd : D ∈ P) (hf : f ∈ D) : p.d.sand ⊆ D := by
  by_contra hn
  obtain ⟨e,he,hne⟩ := Finset.not_subset.mp hn
  have hs : p.d.sand \ D ⊆ p.d.E := Finset.sdiff_subset.trans p.d.cut.1
  have hh : (p.d.E \ (p.d.sand \ D)).Nonempty := by
    obtain ⟨g,hg,hg'⟩ := Finset.not_subset.mp p.d.cut.2
    exact ⟨g,Finset.mem_sdiff.mpr ⟨hg,fun hx => hg' (Finset.mem_sdiff.mp hx).1⟩⟩
  have hj := p.d.src.piece.joined _ hs ⟨e,Finset.mem_sdiff.mpr ⟨he,hne⟩⟩ hh
  obtain ⟨i,hi,hi'⟩ := Finset.not_disjoint_iff.mp hj
  obtain ⟨a,ha,hx⟩ := mem_verts.mp hi
  obtain ⟨b,hb,hy⟩ := mem_verts.mp hi'
  obtain ⟨ha,hna⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hb,hnb⟩ := Finset.mem_sdiff.mp hb
  apply hna
  apply h.shore hr hd (h.liveSand hr ha) hx
  by_cases hsb : b ∈ p.d.sand
  · exact subset_verts (Classical.byContradiction (fun hn => hnb (Finset.mem_sdiff.mpr ⟨hsb,hn⟩)) : b ∈ D) hy
  exact h.beach hr hd hf (mem_inc.mpr ⟨hb,fun h => hsb (mem_del.mpr ⟨hb,h⟩)⟩)
    hy (p.d.leave ha hx)

lemma whole (hr : Reduces M₁ P) (hd : D ∈ P) (hf : f ∈ D) :
    M₁ ⊆ insert p.d.top D := by
  rw [h.all,mid]
  exact Finset.insert_subset (Finset.mem_insert_of_mem hf)
    (Finset.insert_subset_insert _ (Finset.union_subset (h.fourArms hr hd hf) (h.sandKept hr hd hf)))

lemma equal (hr : Reduces M₁ P) (hd : D ∈ P) (hf : f ∈ D) : total P = D := by
  refine Finset.Subset.antisymm ?_ (sub_total hd)
  intro e he
  rcases Finset.mem_insert.mp (h.whole hr hd hf (hr.sub he)) with rfl|he'
  · exact h.shore hr hd he (i:=p.d.point) (by simp [top,point])
      (subset_verts (h.fourArms hr hd hf (p.marked (.inl rfl))) (Finset.mem_insert_self ..))
  exact he'
end Refit

end Fleet
end Liu757


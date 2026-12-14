module

public import OPL.Liu757.Embers

@[expose] public section

/-!
# Two disjoint choices of surviving terminal access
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


omit h in
lemma savedArm (he : e ∈ p.jaws) (hh : e ∉ p.gone M₁ P) : e ∈ total P := by
  by_contra! hx
  have hn : e ≠ p.d.top := fun h => p.out (h ▸ he)
  have hm : e ∈ M₁ := Finset.mem_union_left _ (Finset.mem_insert_of_mem he)
  exact hh (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hm,by simpa using hn⟩,hx⟩)

omit h in
lemma savedSand (hd : e ∈ p.d.board) (he : e ≠ {x,y,w}) (hh : e ∉ p.gone M₁ P) :
    e ∈ total P := by
  by_contra! hx
  have hg := (Finset.mem_inter.mp hd).1
  have hn : e ≠ p.d.top := fun h => p.topfree (Finset.mem_union_right _ (h ▸ hg))
  have hm : e ∈ M₁ := Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hg⟩))
  exact hh (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hm,by simpa using hn⟩,hx⟩)

lemma Ws : ∃ F V₁ e, Runway p.d.board p.W V₁ F ∧ {x,y,w} ∉ F ∧
    (e = p.right ∨ e = p.port) ∧ V₁ ⊆ e := by
  obtain ⟨D,hd⟩ := p.ring.w1.rev.runway (by rw [Finset.union_comm];exact p.pick.j1)
  obtain ⟨F,hf⟩ := p.ring.w2.runway p.pick.j2
  rcases h.Wavoid hd hf with hd'|hf'
  · exact ⟨D,p.V,p.right,hd,hd',.inl rfl,Finset.subset_insert ..⟩
  exact ⟨F,p.T,p.port,hf,hf',.inr rfl,Finset.subset_insert ..⟩

lemma Zs : ∃ F V₁ e, Runway p.d.board p.Z V₁ F ∧ {x,y,w} ∉ F ∧
    (e = p.left ∨ e = p.star) ∧ V₁ ⊆ e := by
  obtain ⟨D,hd⟩ := p.ring.w4.rev.runway (by rw [Finset.union_comm];exact p.pick.j4)
  obtain ⟨F,hf⟩ := p.ring.w5.runway p.pick.j5
  rcases h.Zavoid hd hf with hd'|hf'
  · exact ⟨D,p.I,p.star,hd,hd',.inr rfl,Finset.subset_insert ..⟩
  exact ⟨F,p.U,p.left,hf,hf',.inl rfl,Finset.subset_insert ..⟩

omit h in
lemma paint (he : e ∈ p.jaws) (he' : e ∉ p.gone M₁ P)
    (hs : U ⊆ e) : ∀ i ∈ U, p.hot P i :=
  fun _ hi => p.heated (savedArm (x:=x) (y:=y) (w:=w) he he') (p.fouls
    (Finset.mem_insert_of_mem he)) _ (hs hi)
end Nip

end Fleet
end Liu757


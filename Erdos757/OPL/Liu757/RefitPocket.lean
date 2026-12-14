module

public import OPL.Liu757.JumperEscape

@[expose] public section

/-!
# The five residual rows of an intact block form a one-point pocket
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


local notation "Q₁" => p.dye p.left C₁
open Block
omit h in
lemma shape : ∀ e ∈ Block.base 0, Disjoint e {1,3,4} → e ⊆ interior :=
  by decide +kernel
omit h in
lemma shape' : ∀ e ∈ Block.base 0, e ≠ {1,3,4} → e ⊆ insert 2 interior :=
  by decide +kernel

lemma vacantBlock (ha : a.On Q₁ M₁) (hf : f ∈ a.rows) (hc : credit M₁ a.int = 2) :
    Disjoint p.block a.rows := by
  obtain ⟨ht,he⟩ := h.place ha hf hc
  have hdis : Disjoint a.int p.d.top := by
    by_contra hd
    have hx : p.d.top ∈ Inc M₁ a.int :=
      mem_inc.mpr ⟨Finset.mem_union_left _ (Finset.mem_insert_self ..),fun h' => hd h'.symm⟩
    rw [ha.intact hc] at hx
    exact not_intact ha h.signal.red h.markedIn (p.needle (.inl rfl))
      (p.mooringPoint h.signal.gate ha hx) hc
  apply Finset.disjoint_left.mpr
  intro g hg hj
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hj
  rw [ht] at hr
  have hs : Disjoint r {1,3,4} := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    exact Finset.disjoint_left.mp (p.fore_disjoint hg)
      (h.sub (he.symm ▸ Finset.mem_image_of_mem a.g hi')) (Finset.mem_image_of_mem _ hi)
  exact p.fouls hg (hdis.mono_left (Finset.image_subset_image (shape _ hr hs)))

lemma narrow (ha : a.On Q₁ M₁) (hf : f ∈ a.rows) (hc : credit M₁ a.int = 2) :
    ∀ g ∈ p.d.board, ¬Disjoint g a.int → g ⊆ insert (a.g 2) a.int := by
  intro g hg hq
  have he : g ∈ Inc M₁ a.int := mem_inc.mpr
    ⟨Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_inter.mp hg).1),hq⟩
  rw [ha.intact hc] at he
  obtain ⟨ht,hw⟩ := h.place ha hf hc
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
  rw [ht] at hj
  have hn : j ≠ {1,3,4} := by
    rintro rfl
    exact h.clear (hw.symm ▸ (Finset.mem_inter.mp hg).1)
  have := Finset.image_subset_image (f:=a.g) (shape' j hj hn)
  rw [Finset.image_insert] at this
  exact this

lemma noTouch (ha : a.On Q₁ M₁) (hf : f ∈ a.rows) (hc : credit M₁ a.int = 2)
    (he : e ∈ p.block) : Disjoint e a.int := by
  by_contra hn
  have hm : e ∈ Inc M₁ a.int := mem_inc.mpr ⟨Finset.mem_union_left _ he,hn⟩
  rw [ha.intact hc] at hm
  exact Finset.disjoint_left.mp (h.vacantBlock ha hf hc) he hm
end Refit

end Fleet
end Liu757


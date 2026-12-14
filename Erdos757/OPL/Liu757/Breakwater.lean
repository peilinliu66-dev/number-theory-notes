module

public import OPL.Liu757.Passage

@[expose] public section

/-!
# The disjointness of opposite supports for six separate arms
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

variable {w : α}

namespace SplitFlow
variable (h : SplitFlow d e f w W)
include h

lemma impossible : False := by
  obtain ⟨I,J,ha,hd⟩ := h.dual
  apply ha.stop h.hw hd
  apply (ha.smooth h.hw hd).valid
  have hl := h.linear
  rw [h.whole] at hl ⊢
  have hl' := hl.mono (Finset.subset_insert _ _)
  have hx : d.ρ 5 ∉ verts (insert d.top (insert e (d.wharf e f))) := by
    intro hv0
    obtain ⟨g,hg,hv⟩ := mem_verts.mp hv0
    rcases Finset.mem_insert.mp hg with rfl|hg
    · simp [top] at hv
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact h.single.other (show (2:Fin 7) ≠ 5 by decide) h.first.edge h.first.tip hv
    exact h.miss.2.1 (subset_verts hg hv)
  apply (h.across.new_leaf hl' h.second.tip hx).new_leaf hl
    (show d.hub ∈ d.foot from Finset.mem_insert_self ..)
  intro hv0
  obtain ⟨g,hg,hv⟩ := mem_verts.mp hv0
  rcases Finset.mem_insert.mp hg with rfl|hg
  · exact d.no_hub h.second.edge hv
  rcases Finset.mem_insert.mp hg with rfl|hg
  · simp [hub,top] at hv
  rcases Finset.mem_insert.mp hg with rfl|hg
  · exact d.no_hub h.first.edge hv
  exact h.miss.2.2 (subset_verts hg hv)

end SplitFlow

/-- A certified symmetry of the five-row core. -/
structure Compass where
  π : Fin 7 → Fin 7
  inj : Function.Injective π
  keep : printRows π f7 = f7

def rekey (d : Dock α) (p : Compass) : Dock α where
  E := d.E
  O := d.O
  Q := d.Q
  Z := d.Z
  ρ := d.ρ ∘ p.π
  src := d.src
  inj := d.inj.comp p.inj
  sub := by rw [← print_comp,p.keep];exact d.sub
  full := fun i => d.full (p.π i)

lemma rekey_core (d : Dock α) (p : Compass) : (d.rekey p).core = d.core := by
  change printRows (d.ρ ∘ p.π) f7 = _
  rw [← print_comp,p.keep]

lemma rekey_land (d : Dock α) (p : Compass) : (d.rekey p).land = d.land := by
  rw [land,rekey_core];rfl

lemma rekey_secure (h : d.secure) (p : Compass) : (d.rekey p).secure := by
  rw [secure,rekey_core];exact h

lemma Single.rekey (h : d.Single) (p : Compass) : (d.rekey p).Single := by
  unfold Single;rw [rekey_core,rekey_land];exact h

def turnLeft : Compass where
  π := fun i => ([0,2,1,6,5,4,3] : List (Fin 7))[i.val]'(by exact i.isLt)
  inj := by unfold Function.Injective;decide +kernel
  keep := by unfold f7;decide +kernel

lemma Single.opposite (h : d.Single) (hw : d.secure) (ha : Arms d e f) :
    Disjoint e f := by
  by_contra hn
  obtain ⟨w,he,hf⟩ := Finset.not_disjoint_iff.mp hn
  have ho : Over d e f w :=
    ⟨ha, Wheel.calm hw (d.low (by decide)),he,hf,h.loose⟩
  obtain ⟨W,hW⟩ := ho.border
  apply SplitFlow.impossible (d:=d.rekey turnLeft) (e:=e) (f:=f) (w:=w) (W:=W)
  refine ⟨rekey_secure hw _,h.rekey _,?_,?_,he,?_,hW.touch,?_,?_,?_,?_⟩
  · rw [rekey_land];exact ha.first
  · rw [rekey_land];exact ha.second
  · rw [rekey_core];exact ho.outside
  · exact hW.top (show d.ρ 2 ∈ d.top by simp [top])
  · exact Finset.disjoint_left.mp hW.foot (show d.ρ 5 ∈ d.foot by simp [foot])
  · exact Finset.disjoint_left.mp hW.foot (show d.ρ 6 ∈ d.foot by simp [foot])
  unfold keep;rw [rekey_land];exact hW.sort

end Dock
end Liu757


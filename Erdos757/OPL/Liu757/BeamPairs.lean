module

public import OPL.Liu757.ShiftDeck

@[expose] public section

/-!
# Two finite rematching certificates; a third arm is forced
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 2048

def matesA : Fin 7 → Fin 7 := fun i => ([0,4,3,2,1,5,6] : List (Fin 7))[i.val]'(by exact i.isLt)
def matesB : Fin 7 → Fin 7 := fun i => ([0,4,2,6,1,5,3] : List (Fin 7))[i.val]'(by exact i.isLt)

lemma ruleA : MateRule matesA 2 1 {{1,3,5,6},{2,4,5},{1,3,6}} := by
  unfold MateRule IsTransversal f7
  decide +kernel

lemma ruleB : MateRule matesB 5 2 {{1,2,3,5},{2,4,5},{2,3,5}} := by
  unfold MateRule IsTransversal f7
  decide +kernel

abbrev Facing (i j : Fin 7) := ∀ g ∈ f7, i ∈ g → j ∉ g

lemma faces {i j : Fin 7} (hw : d.secure) (hi : i ≠ 0) (hn : i ≠ j)
    (hp : d.Coarm i j) : Facing i j := by
  obtain ⟨e,he⟩ := d.root hi
  intro g hg ha hb
  have hr : g.image d.ρ ∈ d.core := Finset.mem_image_of_mem _ hg
  have ht : e ∈ d.E ∩ d.O := Finset.mem_inter.mpr
    ⟨(Finset.mem_sdiff.mp he.edge).1,(high_shore hw he.edge he.tip (d.loc _)).1⟩
  have hl := d.src.lin.linear e ht _ (d.sub hr) (fun hh =>
    (Finset.mem_sdiff.mp he.edge).2 (hh.symm ▸ hr))
  exact d.nodup hn (Finset.card_le_one.mp hl _
    (Finset.mem_inter.mpr ⟨he.tip,Finset.mem_image_of_mem _ ha⟩) _
    (Finset.mem_inter.mpr ⟨hp _ he.edge he.tip,Finset.mem_image_of_mem _ hb⟩))

lemma no_cross (hw : d.secure) (ha : d.Coarm 1 4) (hb : d.Coarm 2 3) : False := by
  apply reject hw ruleA _ (by decide) (by decide)
  · intro h
    exact (show ¬ Facing 1 2 by unfold Facing f7;decide)
      (faces hw (by decide) (by decide) h)
  intro i
  fin_cases i
  · exact fun _ _ hx => hx
  · exact ha
  · exact hb
  · exact reverse (by decide) (by decide) hb
  · exact reverse (by decide) (by decide) ha
  · exact fun _ _ hx => hx
  exact fun _ _ hx => hx

lemma triplicate (hw : d.secure) (ha : d.Coarm 1 4) (hb : d.Coarm 3 6) :
    d.Coarm 2 5 := by
  by_contra hn
  refine reject hw ruleB ?_ (by decide) (by decide) hn
  intro i
  fin_cases i
  · exact fun _ _ hx => hx
  · exact ha
  · exact fun _ _ hx => hx
  · exact hb
  · exact reverse (by decide) (by decide) ha
  · exact fun _ _ hx => hx
  exact reverse (by decide) (by decide) hb

end Dock
end Liu757

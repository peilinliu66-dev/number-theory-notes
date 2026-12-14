module

public import OPL.Liu757.DryDock

@[expose] public section

/-!
# The opposition cycle and its twelve symmetries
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

def compassTable (k : Fin 12) : Fin 7 → Fin 7 :=
  ([fun i => ([0,1,2,3,4,5,6] : List (Fin 7))[i.val]'(by exact i.isLt),
    fun i => ([0,1,2,5,6,3,4] : List (Fin 7))[i.val]'(by exact i.isLt),
    fun i => ([0,4,3,6,5,2,1] : List (Fin 7))[i.val]'(by exact i.isLt),
    fun i => ([0,4,3,2,1,6,5] : List (Fin 7))[i.val]'(by exact i.isLt),
    fun i => ([0,5,6,1,2,3,4] : List (Fin 7))[i.val]'(by exact i.isLt),
    fun i => ([0,5,6,3,4,1,2] : List (Fin 7))[i.val]'(by exact i.isLt),
    fun i => ([0,2,1,4,3,6,5] : List (Fin 7))[i.val]'(by exact i.isLt),
    fun i => ([0,2,1,6,5,4,3] : List (Fin 7))[i.val]'(by exact i.isLt),
    fun i => ([0,3,4,5,6,1,2] : List (Fin 7))[i.val]'(by exact i.isLt),
    fun i => ([0,3,4,1,2,5,6] : List (Fin 7))[i.val]'(by exact i.isLt),
    fun i => ([0,6,5,2,1,4,3] : List (Fin 7))[i.val]'(by exact i.isLt),
    fun i => ([0,6,5,4,3,2,1] : List (Fin 7))[i.val]'(by exact i.isLt)] : List (Fin 7 → Fin 7))[k.val]'(by exact k.isLt)

lemma table_cert : ∀ k, Function.Injective (compassTable k) ∧
    printRows (compassTable k) f7 = f7 ∧ compassTable k 0 = 0 := by
  unfold Function.Injective f7
  decide +kernel

def pilot (k : Fin 12) : Compass :=
  ⟨compassTable k,(table_cert k).1,(table_cert k).2.1⟩

lemma pilot_zero (k : Fin 12) : (pilot k).π 0 = 0 := (table_cert k).2.2

lemma table_all : ∀ (i j : Fin 7), Facing i j →
    ∃ k : Fin 12, (pilot k).π 1 = i ∧ (pilot k).π 4 = j := by
  unfold Facing f7
  decide +kernel

lemma co_pilot (d : Dock α) (k : Fin 12) (i j : Fin 7) :
    (d.rekey (pilot k)).Coarm i j ↔ d.Coarm ((pilot k).π i) ((pilot k).π j) := by
  unfold Coarm
  rw [rekey_land];rfl

lemma pick_double (hw : d.secure) (hn : ¬d.Single) :
    ∃ k, (d.rekey (pilot k)).Coarm 1 4 := by
  unfold Single at hn
  push Not at hn
  obtain ⟨g,hg,hh⟩ := hn
  obtain ⟨u,hu,v,hv,hn⟩ := Finset.one_lt_card.mp hh
  obtain ⟨hu,hx⟩ := Finset.mem_inter.mp hu
  obtain ⟨hv,hy⟩ := Finset.mem_inter.mp hv
  rw [d.names] at hx hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  have hi : i ≠ 0 := by rintro rfl;exact d.no_hub hg hu
  have hc := partners hi hg hu hv
  obtain ⟨k,ha,hb⟩ := table_all _ _ (faces hw hi (fun e => hn (congrArg d.ρ e)) hc)
  exact ⟨k,(d.co_pilot k 1 4).mpr (by rw [ha,hb]; exact hc)⟩

lemma paired_02 (hw : d.secure) (ha : d.Coarm 1 4) : ¬ d.Coarm 2 5 := by
  intro hb
  exact no_third (rekey_secure hw (pilot 3))
    ((d.co_pilot 3 1 4).mpr (show d.Coarm 4 1 from reverse (by decide) (by decide) ha))
    ((d.co_pilot 3 3 6).mpr hb)

end Dock
end Liu757

module

public import OPL.Liu757.Cadets

@[expose] public section

/-!
# Renaming the merged tip back on every cargo-only block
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


variable {n : Fin 7}
lemma rampSharp (hn : n = 5 ∨ n = 6) : Sharp p.d.O (p.ramp n) :=
  (p.hw.calm (p.d.low (show n ≠ 0 by rcases hn with rfl|rfl <;> decide))).arm_sharp

lemma retired : p.d.t ∉ verts p.cargo := by
  intro hi
  have := p.room hi (p.d.loc 4)
  simp [top,t] at this

lemma unpin (he : e = p.left ∨ e = p.right) (hred : e ∉ Q)
    (hb : b.On Q p.cargo) : p.d.point ∉ b.int := by
  intro hi
  have hd : deg b.rows p.d.point ≤ 1 := by
    have hg := p.gate_mono (p.normal (p.d.sea_far (Finset.Subset.refl _)))
      (Finset.union_subset_union (show p.jaws ⊆ p.block from Finset.subset_insert ..)
        (Finset.Subset.refl _))
    have ha {g : Finset α} (hh : g ∈ b.rows.filter (p.d.point ∈ ·)) :
        (g = p.left ∨ g = p.right) ∧ g ≠ e := by
      obtain ⟨hh,hi⟩ := Finset.mem_filter.mp hh
      have ht := p.upper hg (mem_fan.mpr ⟨hb.sub hh,hi⟩)
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      exact ⟨ht.resolve_left (fun h => p.topfree (h ▸ hb.sub hh)),fun h =>
        hred (h ▸ (Finset.mem_inter.mp (hb hh)).2)⟩
    refine Finset.card_le_one.mpr fun f hf g hg => ?_
    have := ha hf;have := ha hg
    grind
  have := b.high hi;omega

lemma liftBack (hn : n = 5 ∨ n = 6) (hQ : ∀ f ∈ p.d.sand, f ∈ Q ↔ f ∈ p.d.O)
    (ha : a.On Q p.cargo) (hx : p.d.point ∉ a.int) : Fits p.d.O (p.ramp n) a.int := by
  by_cases hx' : a.rows ⊆ p.ramp n ∩ p.d.O
  · exact Frame.On.fits hx'
  obtain ⟨f,hf,hno⟩ := Finset.not_subset.mp hx'
  obtain ⟨he1,he'⟩ := (p.ordinaryReturn hn hQ (ha.sub hf) (Finset.mem_inter.mp (ha hf)).2).resolve_left hno
  refine a.translate hx (fun hh => p.retired (ha.inside hh)) ?_
  intro g hg
  by_cases hi : p.d.point ∈ g
  · have hh : f = g := Finset.card_le_one.mp (a.once hx) f
      (Finset.mem_filter.mpr ⟨hf,he1⟩) g (Finset.mem_filter.mpr ⟨hg,hi⟩)
    exact hh ▸ he'
  have hh : g.image (Equiv.swap p.d.point p.d.t) = g := by
    refine Finset.image_congr (g:=id) (s:=g) (fun i hi' => Equiv.swap_apply_of_ne_of_ne
      (show i ≠ p.d.point from fun h => hi (h ▸ hi')) (show i ≠ p.d.t from fun he => p.retired (subset_verts (ha.sub hg) (he ▸ hi')))) |>.trans
        Finset.image_id
  rw [hh];exact (p.ordinaryReturn hn hQ (ha.sub hg) (Finset.mem_inter.mp (ha hg)).2).resolve_right (fun hz => hi hz.1)

lemma returning (hn : n = 5 ∨ n = 6) (hQ : ∀ f ∈ p.d.sand, f ∈ Q ↔ f ∈ p.d.O)
    (he : e = p.left ∨ e = p.right) (hred : e ∉ Q)
    (hm : ∀ i, i ∉ verts p.d.core → deg (p.ramp n) i ≤ deg M i + deg G i)
    (ha : a.On Q p.cargo) : migrants M G p.d.core a.int := by
  have hx := p.unpin he hred ha
  have hd : Disjoint a.int (verts p.d.core) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hi hv
    have hd := (a.high hi).trans (deg_subset ha.sub x)
    have hh := p.clearance hv (fun h => hx (h ▸ hi))
    omega
  refine ⟨hd,((p.rampSharp hn).strict (p.liftBack hn hQ ha hx)).trans ?_⟩
  rw [pos_right,pos_right,pos_right,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v hv => hm v (Finset.disjoint_left.mp hd hv)

end Fleet
end Liu757


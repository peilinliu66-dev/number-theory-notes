module

public import OPL.Liu757.SprigCost

@[expose] public section

/-!
# Relabel the only possible new row at a degree-one point
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace Sprig
variable (h : Sprig O E Q Z a e f x y z)
include h


lemma pass (hg : g ∈ brush E a e f x y z) (ho : g ∈ O) (hn : g ≠ {z,x,y}) : g ∈ Q := by
  apply h.risk.tagged ho
  rintro rfl
  have hv : g ∈ E \ brush E a e f x y z := by
    rw [h.diff]
    exact Finset.mem_erase.mpr ⟨hn,h.used⟩
  exact (Finset.mem_sdiff.mp hv).2 hg

lemma brush_ready : Admiss O (brush E a e f x y z) := by
  refine ⟨h.clean, fun _ hg => h.risk.admiss.size _ (h.sub hg),?_⟩
  have hu : ({z,x,y}: Finset α) ∈ brush E a e f x y z ∩ O :=
    Finset.mem_inter.mpr ⟨h.crossbar,(Finset.mem_inter.mp (h.ha h.bar)).2⟩
  have hs : (brush E a e f x y z ∩ O).erase {z,x,y} ⊆ E ∩ Q := by
    intro g hg
    obtain ⟨hn,hg⟩ := Finset.mem_erase.mp hg
    obtain ⟨hg,ho⟩ := Finset.mem_inter.mp hg
    exact Finset.mem_inter.mpr ⟨h.sub hg,h.pass hg ho hn⟩
  have hq := h.risk.admiss.ordinary.mono hs
  have hz : z ∉ verts ((brush E a e f x y z ∩ O).erase {z,x,y}) := by
    intro hz
    obtain ⟨g,hg,hzg⟩ := mem_verts.mp hz
    exact (Finset.mem_erase.mp hg).1
      (h.cap_leaf (Finset.mem_inter.mp (Finset.mem_erase.mp hg).2).1 hzg)
  have hl := h.risk.lin.mono (Finset.inter_subset_inter h.sub (Finset.Subset.refl O))
  rw [←Finset.insert_erase hu] at hl ⊢
  exact hq.new_leaf hl (by simp : z ∈ ({z,x,y}:Finset α)) hz

lemma amend : Amend Q E O (brush E a e f x y z) a.int := by
  refine ⟨h.brush_ready,measure_lt h.proper,?_,?_,fun x _ => deg_subset h.sub x⟩
  · intro g hg
    exact ⟨fun ho => h.pass (h.small hg) ho (fun hn => h.outside (hn ▸ hg)),
      fun hq => h.risk.turn ▸ Finset.mem_insert_of_mem hq⟩
  intro I hi
  obtain ⟨b,hb,rfl⟩ := hi.frame
  have hu : b.On Q E := by
    intro g hg
    obtain ⟨hw,ho⟩ := Finset.mem_inter.mp (hb hg)
    exact Finset.mem_inter.mpr ⟨h.sub hw,h.pass hw ho
      (fun hn => h.forbid_bar hb (Finset.Subset.refl _) (hn ▸ hg))⟩
  exact ⟨hu.fits,h.avoid hb (Finset.Subset.refl _)⟩

end Sprig
end Liu757

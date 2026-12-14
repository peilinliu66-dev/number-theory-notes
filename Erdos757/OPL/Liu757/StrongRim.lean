module

public import OPL.Liu757.RailCert

@[expose] public section

/-!
# No fourteen-point exception survives a rim deletion (§10.2)
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}
lemma Calmed.arm_sharp (h : Calmed O E Q Z v) : Sharp O (del E {v}) := by
  refine ⟨h.unit,?_⟩
  intro I hf
  by_contra! hlo
  obtain ⟨a,ha,rfl⟩ := hf.frame
  have hn : 1 < (del E {v}).card := by
    have hc := Finset.card_le_card ha.sub
    rw [a.six] at hc;omega
  have hr : Risk O (del E {v}) :=
    ⟨h.under (measure_lt h.lower) h.clear h.unit hn,h.nil',h.cost'.ge⟩
  obtain ⟨e,f,x,y,hh⟩ := hr.cross ha (by omega)
  obtain ⟨z,hz⟩ := hh.leaf
  obtain ⟨b,hb⟩ := hz.far
  obtain ⟨hc,hd,ho,_⟩ := hb.exception
  have hall : E ⊆ O := by
    intro e he
    by_cases hv : v ∈ e
    · exact h.ordinary (mem_fan.mpr ⟨he,hv⟩)
    exact ho (mem_del.mpr ⟨he,Finset.disjoint_singleton_right.mpr hv⟩)
  have hgap := h.gap (Finset.subset_inter (Finset.Subset.refl E) hall) (show E.Nonempty from ⟨_,h.mark⟩)
  rw [h.full.2.1,←Finset.erase_eq,Finset.card_erase_of_mem h.here] at hc
  have hh := inc_card_add_del E {v}
  rw [inc_singleton,h.cub] at hh
  omega
end Liu757

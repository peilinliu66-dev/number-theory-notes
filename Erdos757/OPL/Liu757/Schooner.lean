module

public import OPL.Liu757.Tide

@[expose] public section

/-!
# Incidences of the three contacts in the restored system
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

def moor (d : Dock α) (x y z : α) (e : Finset α) := if e ∈ d.sand then e else {x,y,z}

namespace Trio
variable (h : Trio d x y z)
include h

lemma at_contact (he : e ∈ d.crowd) (hi : i ∈ e) (hn : i ∉ verts d.core) :
    (i = x ∧ e = d.gang 1 4 x) ∨ (i = y ∧ e = d.gang 2 5 y) ∨ (i = z ∧ e = d.gang 3 6 z) := by
  rw [d.wireshore] at he
  have hk := (Finset.mem_union.mp he).resolve_left (fun he => hn (subset_verts he hi))
  rw [h.wires_eq] at hk
  have hnr (j : Fin 7) : i ≠ d.ρ j := fun hh => hn (hh.symm ▸ d.loc j)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl <;> simp [gang,hnr] at hi
  · exact .inl ⟨hi,rfl⟩
  · exact .inr (.inl ⟨hi,rfl⟩)
  exact .inr (.inr ⟨hi,rfl⟩)

lemma bound (hn : i ∉ verts d.core) : deg d.crowd i ≤ 1 := by
  have hxy := h.distinct
  have hzx := h.rotate.distinct
  have hyz := h.rotate.rotate.distinct
  apply Finset.card_le_one.mpr
  intro g hg k hk
  have ha := h.at_contact (Finset.mem_filter.mp hg).1 (Finset.mem_filter.mp hg).2 hn
  have hb := h.at_contact (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2 hn
  grind

lemma purchase (hn : i ∉ verts d.core) : deg d.E i ≤ deg (d.line x y z) i := by
  have hd : Disjoint ({({x,y,z} : Finset α)} : Family α) d.sand :=
    Finset.disjoint_singleton_left.mpr h.fresh
  have hh := deg_union hd i
  rw [Finset.singleton_union,deg_single] at hh
  rw [line,hh,deg_del_inc d.E (verts d.core)]
  change deg d.sand i + deg d.crowd i ≤ _ + deg d.sand i
  split
  · have := h.bound hn;omega
  next ha =>
    have he : deg d.crowd i = 0 := Finset.card_eq_zero.mpr
      (Finset.eq_empty_iff_forall_notMem.mpr (fun e he => ha (h.contacts (Finset.mem_filter.mp he).1
        (Finset.mem_filter.mp he).2 hn)))
    omega

lemma surviving (he : e ∈ d.land) (hn : e ∉ ({d.gang 2 5 y,d.gang 3 6 z} : Family α)) :
    e ∈ d.sand ∨ e = d.gang 1 4 x := by
  rw [d.wire_divide,h.wires_eq] at he
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at he hn
  tauto

lemma moving : Voyage d.O d.E (d.hue x y z) (d.line x y z) d.core ∅ ∅
    (d.moor x y z) {d.gang 2 5 y,d.gang 3 6 z} := by
  refine ⟨d.src.sharp,d.cut,fun _ he => h.tone he,?_,?_,?_,?_,?_⟩
  · intro g hg hn
    simp only [Finset.sdiff_empty,moor,line]
    split
    next hs => exact Finset.mem_insert_of_mem hs
    exact Finset.mem_insert_self ..
  · intro g hg hn i hi ho
    rw [moor]
    split
    · exact hi
    next hs =>
      exact h.contacts (mem_inc.mpr ⟨(Finset.mem_sdiff.mp hg).1,fun hv => hs
        (mem_del.mpr ⟨(Finset.mem_sdiff.mp hg).1,hv⟩)⟩) hi ho
  · intro g _ _ hv
    rw [moor] at hv ⊢
    split
    · rfl
    next hs =>
      rw [if_neg hs] at hv
      exact (h.fresh hv).elim
  · intro g hg hn k hk hm hh
    rw [moor,moor] at hh
    by_cases h₁ : g ∈ d.sand <;> by_cases h₂ : k ∈ d.sand <;> simp [h₁,h₂] at hh
    · exact hh
    · exact (h.fresh (hh ▸ h₁)).elim
    · exact (h.fresh (hh.symm ▸ h₂)).elim
    exact ((h.surviving hg hn).resolve_left h₁).trans ((h.surviving hk hm).resolve_left h₂).symm
  intro i hn
  exact (h.purchase hn).trans (Nat.le_add_right ..)
end Trio
end Dock
end Liu757

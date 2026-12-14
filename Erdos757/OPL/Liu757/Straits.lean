module

public import OPL.Liu757.Swell

@[expose] public section

/-!
# The pair replacement with a common true terminal
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

abbrev keep (d : Dock α) (e f : Finset α) := d.land \ {e,f}
abbrev tie (d : Dock α) (w : α) : Finset α := {d.point,w}
abbrev cabin (d : Dock α) (e f : Finset α) (w : α) := insert (d.tie w) (d.keep e f)
abbrev shortdeck (d : Dock α) (e f : Finset α) (w : α) := d.made (d.cabin e f w)
abbrev tag (d : Dock α) (e f : Finset α) := d.fixed ∪ (d.keep e f ∩ d.O)
abbrev wick (d : Dock α) := del d.E {d.point}
abbrev wake (d : Dock α) (f : Finset α) (w : α) : Family α := {(f.erase d.t).erase w}
abbrev mooring (d : Dock α) (e f : Finset α) (w : α) :=
  d.rack d.wick (d.tag e f) (d.shortdeck e f w) (d.wake f w) id {f} 1

def Unlinked (d : Dock α) : Prop :=
  ∀ g ∈ d.land ∩ d.O, d.ρ 2 ∈ g → d.ρ 3 ∉ g

structure Over (d : Dock α) (e f : Finset α) (w : α) : Prop extends Arms d e f where
  calm : Calmed d.O d.E d.Q d.Z d.point
  first_touch : w ∈ e
  second_touch : w ∈ f
  loose : d.Unlinked

variable {w : α}
namespace Over
variable (h : Over d e f w)
include h

lemma outside : w ∉ verts d.core := by
  intro hc
  exact h.diff (Finset.card_le_one.mp (d.solo hc) e
    (Finset.mem_filter.mpr ⟨h.first.edge,h.first_touch⟩) f
    (Finset.mem_filter.mpr ⟨h.second.edge,h.second_touch⟩))

lemma not_rim (i : Fin 7) : w ≠ d.ρ i := fun hh => h.outside (by subst w;exact d.loc i)

lemma tie_size : (d.tie w).card = 2 := Finset.card_pair (h.not_rim 1).symm

lemma wk (hk : g ∈ d.keep e f) : g ∈ d.land := (Finset.mem_sdiff.mp hk).1

lemma miss (hk : g ∈ d.keep e f) : d.point ∉ g ∧ d.t ∉ g := by
  obtain ⟨hg,hh⟩ := Finset.mem_sdiff.mp hk
  exact ⟨fun hv => hh (Finset.mem_insert.mpr (.inl (h.first.only hg hv))),
    fun hv => hh (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (h.second.only hg hv))))⟩

lemma keep_sub : d.keep e f ⊆ d.wick := fun g hg => mem_del.mpr
  ⟨(Finset.mem_sdiff.mp (h.wk hg)).1,Finset.disjoint_singleton_right.mpr (h.miss hg).1⟩

lemma old_rows : d.wick \ d.core = insert f (d.keep e f) := by
  ext g
  constructor
  · intro hg
    obtain ⟨hg,hg'⟩ := Finset.mem_sdiff.mp hg
    obtain ⟨hg,hg1⟩ := mem_del.mp hg
    by_cases hh : g = f
    · exact Finset.mem_insert.mpr (.inl hh)
    have hne : g ≠ e := fun hh => Finset.disjoint_left.mp hg1 (hh.symm ▸ h.first.tip)
      (Finset.mem_singleton_self _)
    exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hg,hg'⟩,by simp [hh,hne]⟩)
  intro hh
  rcases Finset.mem_insert.mp hh with rfl|hg
  · exact Finset.mem_sdiff.mpr ⟨mem_del.mpr ⟨(Finset.mem_sdiff.mp h.second.edge).1,
      Finset.disjoint_singleton_right.mpr h.right⟩,(Finset.mem_sdiff.mp h.second.edge).2⟩
  exact Finset.mem_sdiff.mpr ⟨h.keep_sub hg,(Finset.mem_sdiff.mp (h.wk hg)).2⟩

lemma base : del d.wick (verts d.core) = d.sand := by
  ext g
  constructor
  · intro hh
    exact mem_del.mpr ⟨(mem_del.mp (mem_del.mp hh).1).1,(mem_del.mp hh).2⟩
  intro hh
  exact mem_del.mpr ⟨mem_del.mpr ⟨(mem_del.mp hh).1,Finset.disjoint_singleton_right.mpr
    (fun h' => d.leave hh h' (d.loc 1))⟩,(mem_del.mp hh).2⟩

lemma sand_keep : d.sand ⊆ d.keep e f := by
  intro g hg
  refine Finset.mem_sdiff.mpr ⟨d.sand_in hg,?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro (rfl|rfl)
  · exact d.leave hg h.first.tip (d.loc 1)
  exact d.leave hg h.second.tip (d.loc 4)

lemma apart : Disjoint d.fixed (d.cabin e f w) := by
  apply Finset.disjoint_right.mpr
  intro g hg hi
  rcases Finset.mem_insert.mp hg with rfl|hk
  · exact h.outside (d.internal (subset_verts hi (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _))))
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact (h.miss hk).1 (Finset.mem_insert_self ..)
  rw [Finset.mem_singleton.mp hi] at hk
  exact d.no_hub (h.wk hk) (Finset.mem_insert_self ..)

lemma distinct : d.tie w ∉ d.keep e f := fun hh => (h.miss hh).1 (Finset.mem_insert_self ..)
lemma label (hg : g ∈ d.keep e f) : g ∈ d.tag e f ↔ g ∈ d.O := by
  have hn : g ∉ d.fixed := Finset.disjoint_right.mp h.apart (Finset.mem_insert_of_mem hg)
  rw [tag,Finset.mem_union,or_iff_right hn,Finset.mem_inter,and_iff_right hg]
lemma pair_red : d.tie w ∉ d.tag e f := by
  intro hh
  rcases Finset.mem_union.mp hh with hh|hh
  · exact Finset.disjoint_right.mp h.apart (Finset.mem_insert_self ..) hh
  exact h.distinct (Finset.mem_inter.mp hh).1

end Over
end Dock
end Liu757

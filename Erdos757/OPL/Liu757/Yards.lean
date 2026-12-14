module

public import OPL.Liu757.BeamPairs

@[expose] public section

/-!
# Three double arms and their exterior contacts
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

abbrev wires (d : Dock α) := Inc d.land (verts d.core)
abbrev crowd (d : Dock α) := Inc d.E (verts d.core)
abbrev gang (d : Dock α) (i j : Fin 7) (x : α) := ({d.ρ i,d.ρ j,x} : Finset α)

lemma wire_pre (d : Dock α) (he : e ∈ d.wires) :
    ∃ i : Fin 7, i ≠ 0 ∧ d.ρ i ∈ e := by
  obtain ⟨hh,hn⟩ := mem_inc.mp he
  obtain ⟨u,hu,hc⟩ := Finset.not_disjoint_iff.mp hn
  rw [d.names] at hc
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
  exact ⟨i,fun hi => d.no_hub hh (hi ▸ hu),hu⟩

lemma wireshore (d : Dock α) : d.crowd = d.core ∪ d.wires := by
  ext e;rw [Finset.mem_union,crowd,wires,mem_inc,mem_inc,land,Finset.mem_sdiff]
  by_cases hh : e ∈ d.core
  · obtain ⟨x,hx⟩ := d.src.piece.clean e (d.inside hh)
    exact iff_of_true ⟨d.inside hh,Finset.not_disjoint_iff.mpr ⟨x,hx,subset_verts hh hx⟩⟩ (.inl hh)
  simp [hh]

lemma wire_divide (d : Dock α) : d.land = d.wires ∪ d.sand := by
  ext e
  constructor
  · intro he
    by_cases hh : Disjoint e (verts d.core)
    · exact Finset.mem_union_right _ (mem_del.mpr ⟨(Finset.mem_sdiff.mp he).1,hh⟩)
    exact Finset.mem_union_left _ (mem_inc.mpr ⟨he,hh⟩)
  intro he
  rcases Finset.mem_union.mp he with he|he
  · exact (mem_inc.mp he).1
  exact d.sand_in he

lemma wire_tag (hw : d.secure) : d.crowd ⊆ d.E ∩ d.O := by
  intro e he
  rw [d.wireshore] at he
  rcases Finset.mem_union.mp he with hi|hi
  · exact d.sub hi
  obtain ⟨i,_,hv⟩ := d.wire_pre hi
  have he := (mem_inc.mp hi).1
  exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp he).1,(high_shore hw he hv (d.loc _)).1⟩

lemma find_stud (hw : d.secure) {i j : Fin 7} (hi : i ≠ 0) (hn : i ≠ j)
    (hc : d.Coarm i j) :
    ∃ x, x ∉ verts d.core ∧ d.gang i j x ∈ d.land := by
  obtain ⟨e,he⟩ := d.root hi
  obtain ⟨x,hx,h'⟩ := shore hw he.edge
  have ho := (high_shore hw he.edge he.tip (d.loc _)).1
  have hl := d.src.lin.card3 _ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp he.edge).1,ho⟩)
  have ha : d.gang i j x = e := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset he.tip (Finset.insert_subset (hc e he.edge he.tip)
        (Finset.singleton_subset_iff.mpr hx))
    rw [hl]
    exact (Finset.card_eq_three.mpr ⟨d.ρ i,d.ρ j,x,d.nodup hn,fun hh => h' (hh ▸ d.loc i),
      fun hh => h' (hh ▸ d.loc j),rfl⟩).ge
  exact ⟨x,h',ha.symm ▸ he.edge⟩

structure Trio (d : Dock α) (x y z : α) : Prop where
  safe : d.secure
  xout : x ∉ verts d.core
  yout : y ∉ verts d.core
  zout : z ∉ verts d.core
  one : d.gang 1 4 x ∈ d.land
  two : d.gang 2 5 y ∈ d.land
  three : d.gang 3 6 z ∈ d.land

lemma three_arms (hw : d.secure) (a : d.Coarm 1 4) (b : d.Coarm 2 5) (c : d.Coarm 3 6) :
    ∃ x y z, Trio d x y z := by
  obtain ⟨x,hx,he⟩ := find_stud hw (by decide) (by decide) a
  obtain ⟨y,hy,hf⟩ := find_stud hw (by decide) (by decide) b
  obtain ⟨z,hz,hg⟩ := find_stud hw (by decide) (by decide) c
  exact ⟨x,y,z,hw,hx,hy,hz,he,hf,hg⟩

lemma peer (d : Dock α) {i : Fin 7} (hi : i ≠ 0)
    (he : e ∈ d.land) (hx : d.ρ i ∈ e) (hf : f ∈ d.land) (hy : d.ρ i ∈ f) :
    e = f := by
  obtain ⟨g,hg⟩ := d.root hi
  exact (hg.only he hx).trans (hg.only hf hy).symm

lemma stud (d : Dock α) {i j : Fin 7} (he : d.gang i j x ∈ d.land) :
    d.gang i j x ∈ d.wires := mem_inc.mpr ⟨he,Finset.not_disjoint_iff.mpr
      ⟨_,Finset.mem_insert_self ..,d.loc i⟩⟩

end Dock
end Liu757

module

public import OPL.Liu757.Cargo

@[expose] public section

/-!
# Only the merged tip could carry a new interior
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


lemma Frame.once (a : Frame α) (hx : x ∉ a.int) : deg a.rows x ≤ 1 := by
  by_cases hh : x ∈ verts a.rows
  · obtain ⟨e,he,hi⟩ := mem_verts.mp hh
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
    change deg (printRows a.g (Block.base a.t)) _ ≤ 1
    rw [print_deg a.inj]
    have hb : ∀ t : Fin 3, ∀ i : Fin 9, i ∉ Block.interior → deg (Block.base t) i ≤ 1 :=
      by decide +kernel
    exact hb a.t i (fun hi => hx (Finset.mem_image_of_mem _ hi))
  apply Finset.card_le_one.mpr; intro e he; exact (hh (subset_verts (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2)).elim

lemma Frame.translate (a : Frame α) (hx : x ∉ a.int) (hy : y ∉ a.int)
    (hs : ∀ e ∈ a.rows, e.image (Equiv.swap x y) ∈ E ∩ O) : Fits O E a.int := by
  refine ⟨a.t,(Equiv.swap x y) ∘ a.g,(Equiv.swap x y).injective.comp a.inj,?_,?_⟩
  · intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    rw [← Finset.image_image]
    exact hs _ (Finset.mem_image_of_mem _ hf)
  change a.int = Block.interior.image _
  refine Finset.image_congr ?_
  intro i hi
  have hh : a.g i ∈ a.int := Finset.mem_image_of_mem _ hi
  exact (Equiv.swap_apply_of_ne_of_ne (show a.g i ≠ x from fun h => hx (h ▸ hh)) (show a.g i ≠ y from fun h => hy (h ▸ hh))).symm

namespace Dock
variable {d : Dock α}
attribute [local irreducible] f7

/-- On removing V and L the remaining row at each ordinary rim tip is unique.
Only the pair of identified tips may use the swapped name. -/
structure Heads (d : Dock α) (E Q M G : Family α) : Prop where
  sharp : Sharp d.O E
  thin : ∀ v ∈ verts d.core, v ≠ d.ρ 1 → deg (M \ d.fixed) v ≤ 1
  erase : d.ρ 4 ∉ verts M
  lift : ∀ e ∈ M \ d.fixed, e ∈ Q → e ∈ E ∩ d.O ∨
    (d.ρ 1 ∈ e ∧ e.image (Equiv.swap (d.ρ 1) (d.ρ 4)) ∈ E ∩ d.O)
  tail : Pendant M d.foot (d.ρ 0)
  bill : ∀ v, v ∉ verts d.core → deg E v ≤ deg M v + deg G v

namespace Heads
variable (h : Heads d E Q M G)
include h

lemma low (hv : v ∈ verts d.core) (hx : v ≠ d.ρ 1) : deg M v ≤ 2 := by
  have hc : deg d.fixed v ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · rfl
    · exact (Finset.disjoint_left.mp d.cross hi' hj').elim
    · exact (Finset.disjoint_left.mp d.cross hj' hi').elim
    · rfl
  have hs : M ⊆ (M \ d.fixed) ∪ d.fixed := by intro i hi; exact Finset.mem_union.mpr ((Classical.em (i ∈ d.fixed)).symm.imp_left (fun hn => Finset.mem_sdiff.mpr ⟨hi,hn⟩))
  have hh := (deg_subset hs v)
  have hsum := deg_add_inter (M \ d.fixed) d.fixed v
  have := h.thin v hv hx
  omega

lemma clear (ha : a.On Q M) (hx : d.ρ 1 ∉ a.int) : a.rows ⊆ M \ d.fixed := by
  intro e he
  refine Finset.mem_sdiff.mpr ⟨ha.sub he,?_⟩
  intro hg
  have ht : ∃ i ∈ e, 3 ≤ deg a.rows i := by
    rcases Finset.mem_insert.mp hg with rfl|hh
    · exact Frame.tall he (fun hj => hx (hj (Finset.mem_insert_self ..)))
    rw [Finset.mem_singleton.mp hh] at he ⊢
    exact a.order_three he h.tail.tip ((deg_subset ha.sub _).trans
      (pendant_iff.mp ⟨_,h.tail⟩).le)
  obtain ⟨i,hi,ht⟩ := ht
  by_cases h1 : i = d.ρ 1
  · subst i;have := a.once hx;omega
  have hl := h.low (d.internal (subset_verts hg hi)) h1
  have := deg_subset ha.sub i;omega


lemma move (ha : a.On Q M) (hx : d.ρ 1 ∉ a.int) : Fits d.O E a.int := by
  have hs := h.clear ha hx
  by_cases hx' : a.rows ⊆ E ∩ d.O
  · exact Frame.On.fits hx'
  obtain ⟨e,he,hno⟩ := Finset.not_subset.mp hx'
  obtain ⟨he1,he'⟩ := (h.lift _ (hs he) (Finset.mem_inter.mp (ha he)).2).resolve_left hno
  refine a.translate hx (fun hh => h.erase (ha.inside hh)) ?_
  intro f hf
  by_cases hi : d.ρ 1 ∈ f
  · have hh : e = f := Finset.card_le_one.mp (a.once hx) e
      (Finset.mem_filter.mpr ⟨he,he1⟩) f (Finset.mem_filter.mpr ⟨hf,hi⟩)
    exact hh ▸ he'
  have hh : f.image (Equiv.swap (d.ρ 1) (d.ρ 4)) = f := by
    refine Finset.image_congr (g:=id) (s:=f) (fun i hi' => Equiv.swap_apply_of_ne_of_ne
      (show i ≠ d.ρ 1 from fun h => hi (h ▸ hi')) (show i ≠ d.ρ 4 from fun he => h.erase (subset_verts (ha.sub hf) (he ▸ hi')))) |>.trans
        Finset.image_id
  rw [hh];exact (h.lift _ (hs hf) (Finset.mem_inter.mp (ha hf)).2).resolve_right (fun hz => hi hz.1)

lemma migrate (hf : Fits Q M I) (hx : d.ρ 1 ∉ I) : migrants M G d.core I := by
  obtain ⟨a,ha,rfl⟩ := hf.frame
  have hd : Disjoint a.int (verts d.core) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hi hv
    have hd := (a.high hi).trans (deg_subset (h.clear ha hx) x)
    have hh := h.thin x hv (fun h => hx (h ▸ hi))
    omega
  refine ⟨hd,(h.sharp.strict (h.move ha hx)).trans ?_⟩
  rw [pos_right,pos_right,pos_right,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v hv => h.bill v (Finset.disjoint_left.mp hd hv)

end Heads
end Dock
end Liu757

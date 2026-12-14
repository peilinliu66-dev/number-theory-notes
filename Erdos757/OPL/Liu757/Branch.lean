module

public import OPL.Liu757.TightBack

@[expose] public section

/-!
# Three arms at the circuit, up to simultaneous permutation
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


structure Branch (O E Q : Family α) (Z : Finset α) (C : Family α) (v x y : α)
    (e f g : Finset α) : Prop extends Ribbon O E Q Z C where
  order : endsC C = {v,x,y}
  vx : v ≠ x
  vy : v ≠ y
  xy : x ≠ y
  e0 : Pendant (E \ C) e v
  f0 : Pendant (E \ C) f x
  g0 : Pendant (E \ C) g y

namespace Branch
variable (h : Branch O E Q Z C v x y e f g)
include h


lemma rot : Branch O E Q Z C x y v f g e :=
  ⟨h.toRibbon,by rw [h.order]; ext; simp; tauto,h.xy,h.vx.symm,h.vy.symm,h.f0,h.g0,h.e0⟩

lemma swap : Branch O E Q Z C v y x e g f :=
  ⟨h.toRibbon,by rw [h.order]; ext; simp; tauto,h.vy,h.vx,h.xy.symm,h.e0,h.g0,h.f0⟩

lemma ve : v ∈ endsC C := by rw [h.order];simp
lemma vc : v ∈ verts C := endsC_sub h.ve
lemma ee : e ∈ E := (Finset.mem_sdiff.mp h.e0.edge).1
lemma eo : e ∈ O := h.ordinary h.e0.edge h.e0.tip h.vc
lemma ec : e ∩ verts C = {v} :=
  (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
    (Finset.mem_inter.mpr ⟨h.e0.tip,h.vc⟩))
      (by rw [h.no_double h.e0.edge h.e0.tip h.vc,Finset.card_singleton])).symm
lemma only_e (hu : u ∈ e) (hv : u ∈ verts C) : u = v :=
  Finset.mem_singleton.mp (h.ec ▸ Finset.mem_inter.mpr ⟨hu,hv⟩ : u ∈ ({v}:Finset α))
lemma miss_e : x ∉ e := fun hh => h.vx (h.only_e hh h.rot.vc).symm
lemma ef : e ≠ f := fun hh => h.miss_e (hh.symm ▸ h.f0.tip)
lemma efresh : e ∉ backRows E C := fun hh =>
  Finset.disjoint_left.mp (mem_del.mp hh).2 h.e0.tip h.vc

lemma ev : E = C ∪ backRows E C ∪ {e,f,g} := by
  apply Finset.Subset.antisymm _ (Finset.union_subset
    (Finset.union_subset h.sub (del_subset ..))
    (Finset.insert_subset h.ee (Finset.insert_subset h.rot.ee
      (Finset.singleton_subset_iff.mpr h.rot.rot.ee))))
  intro d hd
  by_cases hh : d ∈ C
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hh)
  by_cases hl : Disjoint d (verts C)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_del.mpr ⟨hd,hl⟩))
  obtain ⟨p,hp,hc⟩ := Finset.not_disjoint_iff.mp hl
  have hs := Finset.mem_sdiff.mpr ⟨hd,hh⟩
  have ht := h.end_of hs hp hc
  rw [h.order] at ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  refine Finset.mem_union_right _ ?_
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rcases ht with rfl|rfl|rfl
  · exact .inl (h.e0.only hs hp)
  · exact .inr (.inl (h.f0.only hs hp))
  · exact .inr (.inr (h.g0.only hs hp))

lemma hv : del E {v} = del C {v} ∪ backRows E C ∪ {f,g} := by
  ext d
  have hb : ∀ u ∈ backRows E C, v ∉ u := fun _ hu hv =>
    Finset.disjoint_left.mp (mem_del.mp hu).2 hv h.vc
  have ev : d ∈ E ↔ d ∈ C ∨ d ∈ backRows E C ∨ d = e ∨ d = f ∨ d = g := by
    conv_lhs => rw [h.ev]
    simp; tauto
  simp only [mem_del, ev, Finset.disjoint_singleton_right, Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton]
  have h1 : d = e → v ∈ d := by rintro rfl;exact h.e0.tip
  have h2 : d = f → v ∉ d := by rintro rfl;exact h.rot.swap.miss_e
  have h3 : d = g → v ∉ d := by rintro rfl;exact h.rot.rot.miss_e
  have h4 := hb d
  tauto

end Branch

lemma Ribbon.branch (h : Ribbon O E Q Z C) :
    ∃ v x y e f g, Branch O E Q Z C v x y e f g ∧
      (Can (backRows E C) {f} ↔ Can (backRows E C) {g}) := by
  classical
  obtain ⟨v,x,y,hvx,hvy,hxy,he⟩ := Finset.card_eq_three.mp h.three
  obtain ⟨e,hv⟩ := h.stem (x:=v) (by rw [he];simp)
  obtain ⟨f,hx⟩ := h.stem (x:=x) (by rw [he];simp)
  obtain ⟨g,hy⟩ := h.stem (x:=y) (by rw [he];simp)
  have hb : Branch O E Q Z C v x y e f g := ⟨h,he,hvx,hvy,hxy,hv,hx,hy⟩
  by_cases hh : Can (backRows E C) {f} ↔ Can (backRows E C) {g}
  · exact ⟨_,_,_,_,_,_,hb,hh⟩
  by_cases hi : Can (backRows E C) {g} ↔ Can (backRows E C) {e}
  · exact ⟨_,_,_,_,_,_,hb.rot,hi⟩
  exact ⟨_,_,_,_,_,_,hb.rot.rot,by tauto⟩

end Liu757

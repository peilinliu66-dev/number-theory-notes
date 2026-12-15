/-
The separating principle for tuples in the rational ultrafield.
Everything happens in the actual finitely generated subfield, not in a
formal polynomial ring with independent indeterminates.
-/
import JSP269.LogTest
import OAI.NumberTheory.Vojta.Geometry.Ultrafield.BoundedHeight
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

noncomputable section
open Filter Real Module IntermediateField
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open scoped Classical
namespace JSP269.Scale
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {J : Type} [Fintype J]

theorem matchK {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
    (jac : BoundedDegreeJacobianBound) (φ : K →+* U u)
    (hH : Tendsto H u atTop)
    (hht : ∀ x : K, ∃ C, ∀ᶠ i in u, height (evalK φ x i) ≤ C * H i)
    {A : Type} [Finite A] (g : A → K)
    (hspan : adjoin ℚ (Set.range g) = ⊤)
    (hc : ∀ a, Cheap H (φ (g a))) (hn : ∀ a, g a ≠ 0)
    (x y : J → A) (hxy : ∑ i, g (x i) = ∑ i, g (y i))
    (hsep : ∀ i j, i ≠ j →
      ¬ Tiny H (φ (g (x i) / g (x j))) ∧ ¬ Tiny H (φ (g (y i) / g (y j))))
    (i : J) : ∃ j, g (x i) = g (y j) := by
  obtain ⟨I,r,hr,hsp,hli⟩ := exists_linearIndependent' K (dlog ℚ ∘ g)
  let : Finite I := Finite.of_injective _ hr
  let : Fintype I := Fintype.ofFinite _
  have h := hsp.trans (show Submodule.span K (Set.range (dlog ℚ ∘ g)) = ⊤ by
    rw [Set.range_comp,span_dlog_eq,dSpan_eq_top,hspan]
    exact top_unique (le_acl _))
  let b := Basis.mk hli h.ge
  have hb (i : I) : b i = dlog ℚ (g (r i)) := by simp [b]
  let T := mkTest jac φ hH hht b (g ∘ r) hb (fun i => hn _) (fun i => hc _)
  have hz (a : A) : T.reg (g a) :=
    ⟨hn _,fun i => small_dlog_coord jac φ hH hht b (g ∘ r) hb
      (fun i => hn _) (fun i => hc _) i _ (hn _) (hc _)⟩
  exact T.match_value (g ∘ x) (g ∘ y) (fun i => ⟨hz _,hz _⟩)
    (fun i => ⟨hn _, hn _⟩) hsep hxy i

theorem matchU (jac : BoundedDegreeJacobianBound) (hH : Tendsto H u atTop)
    (x y : J → U u)
    (hx : ∀ i, x i ≠ 0 ∧ x i ∈ Ultrafield.bddHeight hH ∧ Cheap H (x i))
    (hy : ∀ i, y i ≠ 0 ∧ y i ∈ Ultrafield.bddHeight hH ∧ Cheap H (y i))
    (hxy : ∑ i, x i = ∑ i, y i)
    (hsep : ∀ i j, i ≠ j → ¬ Tiny H (x i / x j) ∧ ¬ Tiny H (y i / y j))
    (i : J) : ∃ j, x i = y j := by
  let z : Bool × J → U u := fun p => if p.1 then x p.2 else y p.2
  have hz (p) : z p ≠ 0 ∧ z p ∈ Ultrafield.bddHeight hH ∧ Cheap H (z p) := by
    rcases p with ⟨(_|_),j⟩
    · exact hy _
    · exact hx _
  let K := adjoin ℚ (Set.range z)
  let : Algebra.EssFiniteType ℚ K := IntermediateField.essFiniteType_iff.mpr
    (fg_adjoin_of_finite (Set.finite_range z))
  let g : Bool × J → K := fun p => ⟨z p,subset_adjoin _ _ (Set.mem_range_self _)⟩
  have hspan : adjoin ℚ (Set.range g) = ⊤ := by
    apply IntermediateField.map_injective K.val
    rw [adjoin_map, ← Set.range_comp,← AlgHom.fieldRange_eq_map,fieldRange_val]
    rfl
  let B : IntermediateField ℚ (U u) :=
    (Ultrafield.bddHeight hH).toIntermediateField (fun q => by
      change (q : U u) ∈ _; exact SubfieldClass.ratCast_mem _ _)
  have hK : K ≤ B := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨p,rfl⟩
    exact (hz p).2.1
  let φ := K.val.toRingHom
  have hn (a) : g a ≠ 0 := by intro hh; exact (hz a).1 ((congrArg φ hh).trans (map_zero _))
  have hs : ∑ j, g (true,j) = ∑ j, g (false,j) := by
    apply φ.injective
    rw [map_sum,map_sum]; exact hxy
  obtain ⟨j,hj⟩ := matchK jac φ hH (fun a => (Ultrafield.mem_bddHeight (h := hH) (x := φ a)).mp (hK a.property))
    g hspan (fun a => (hz a).2.2) hn (fun j => (true,j)) (fun j => (false,j)) hs
    (fun j k hjk => by rw [map_div₀,map_div₀]; exact hsep j k hjk) i
  exact ⟨j,congrArg φ hj⟩

end JSP269.Scale

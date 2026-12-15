/-
Pass from a family of actual integer level sets to the genuine
absolute differential rank over the rational ultrafield.
-/
import JSP269.RankLimit

noncomputable section
open Module Matrix Finset Real Filter KaehlerDifferential IntermediateField
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open JSP269.Scale
open scoped Classical

namespace JSP269.Vertical
variable {u : Ultrafilter ℕ} {P : ℕ → ℕ} {T : Type} [Fintype T]
variable {m k : ℕ}

def uq (u : Ultrafilter ℕ) (f : ℕ → ℕ) : U u :=
  Ultrafield.mk fun n => (f n : ℚ)

theorem rank_cap (jac : BoundedDegreeJacobianBound)
    (hp : Tendsto P u atTop) (hp' : ∀ n, 1 < P n) (hk : 0 < k)
    {θ δ : ℝ} (hθ : 0 < θ) (hδ : θ + θ ≤ δ) (hθ' : θ + θ < 1)
    (x : ℕ → Slots T m → ℕ) (B : ℕ → Fin m → ℕ)
    (hl : ∀ n, Layer k (P n) δ (B n) (x n))
    (s : Fin m)
    (hai : AlgebraicIndependent ℚ (fun t => uq u (fun n => x n (some (t,s))))) :
    (Fintype.card T : ℝ) * θ ≤ (k : ℝ) + 3 := by
  let z : Slots T m → U u := fun j => uq u (fun n => x n j)
  let H : ℕ → ℝ := fun n => log (P n : ℝ)
  have hH : Tendsto H u atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hp)
  have hz (p) : z p ≠ 0 ∧ z p ∈ Ultrafield.bddHeight hH := by
    unfold z uq
    rw [Ultrafield.mk_ne_zero,Ultrafield.mk_mem_bddHeight]
    refine ⟨.of_forall (fun n => Nat.cast_ne_zero.mpr (layer_pos (hl n) p).ne'),
      ⟨((k+1:ℕ):ℝ),.of_forall fun n => ?_⟩⟩
    have h₁ : (1:ℝ) ≤ x n p := by
      exact_mod_cast (show 1 ≤ x n p from layer_pos (hl n) p)
    rw [←Int.cast_natCast (R := ℚ) (x n p),height_intCast,Int.norm_natCast,max_eq_right h₁]
    unfold H
    rw [← Real.log_pow]
    exact log_le_log (zero_lt_one.trans_le h₁) (by exact_mod_cast layer_upper (hp' n) (hl n) p)
  let K := adjoin ℚ (Set.range z)
  let : Algebra.EssFiniteType ℚ K := IntermediateField.essFiniteType_iff.mpr
    (fg_adjoin_of_finite (Set.finite_range z))
  let g : Slots T m → K := fun j => ⟨z j,subset_adjoin _ _ (Set.mem_range_self _)⟩
  have hspan : adjoin ℚ (Set.range g) = ⊤ := by
    apply IntermediateField.map_injective K.val
    rw [adjoin_map, ←Set.range_comp, ←AlgHom.fieldRange_eq_map,fieldRange_val]
    rfl
  let W : IntermediateField ℚ (U u) :=
    (Ultrafield.bddHeight hH).toIntermediateField (fun q => by
      change (q : U u) ∈ _; exact SubfieldClass.ratCast_mem _ _)
  have hK : K ≤ W := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨p,rfl⟩
    exact (hz p).2
  let φ := K.val.toRingHom
  have hne (a) : g a ≠ 0 := fun h => (hz a).1 ((congrArg φ h).trans (map_zero _))
  have hsum (t : T) : ∑ j, g (some (t,j)) ^ k = g none := by
    apply φ.injective
    rw [map_sum]
    simp only [map_pow]
    change (∑ j : Fin m, z (some (t,j)) ^ k) = z none
    unfold z uq
    simp only [← map_pow,←map_sum]
    apply congrArg Ultrafield.mk
    funext n
    simp only [Finset.sum_apply,Pi.pow_apply]
    exact_mod_cast ((hl n).2.2 t).2
  obtain ⟨I,e,he,hsp,hli⟩ := exists_linearIndependent' K (D ℚ K ∘ g)
  let : Finite I := Finite.of_injective e he
  let : Fintype I := Fintype.ofFinite _
  have h := hsp.trans (show Submodule.span K (Set.range (D ℚ K ∘ g)) = ⊤ by
    rw [Set.range_comp]
    change dSpan ℚ (Set.range g) = ⊤
    rw [dSpan_eq_top, hspan]
    exact top_unique (le_acl _))
  let b := Basis.mk hli h.ge
  have hb (i : I) : b i = D ℚ K (g (e i)) := by simp [b]
  have hht := fun a : K => (Ultrafield.mem_bddHeight (h := hH) (x := φ a)).mp (hK a.property)
  have hup := rank_limit jac φ hp hk hθ hδ hθ' hht b g hne x B (fun _ => rfl) hsum hl e hb
  have h₁ : AlgebraicIndependent ℚ (fun t => g (some (t,s))) :=
    AlgebraicIndependent.of_comp K.val hai
  have h₂ := (ai_iff_li_differential.mp h₁).fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis b] at h₂
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₂) hθ.le).trans hup

end JSP269.Vertical

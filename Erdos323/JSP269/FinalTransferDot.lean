/-
Transfer from special positive boxes with bounded multiplicities to the exact problem 323
count function. This file asserts no unconditional finite-fiber input.
-/
import JSP269.Both

noncomputable section
open Filter Finset Asymptotics
open scoped Classical
namespace JSP269

def BoundedGoodBoxes (m k : ℕ) (η : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ᶠ P : ℕ in atTop,
    ∃ S : Finset (Fin m → ℕ),
      (∀ a ∈ S, ∀ i, a i ≤ P) ∧
      (P:ℝ)^((m:ℝ)-η) ≤ C * (S.card:ℝ) ∧
      ∀ n : ℕ, (S.filter (fun a => value k a = n)).card ≤ M

lemma image_bound_of_weak_box {m k P x : ℕ} {S : Finset (Fin m → ℕ)}
    (hS : ∀ a ∈ S, ∀ i, a i ≤ P) (hx : m*P^k ≤ x) :
    (S.image (value k)).card ≤ f k m x := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ ((Set.finite_Iic x).subset (fun n hn => hn.1))
  intro n hn
  have hmem : n ∈ S.image (value k) := hn
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hmem
  refine ⟨?_,a,rfl⟩
  refine le_trans ?_ hx
  simpa [value] using Finset.sum_le_sum (s := univ)
    (fun i _ => Nat.pow_le_pow_left (hS a ha i) k)

theorem lower_of_bounded_good_boxes {m k : ℕ} {η : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hη : η ≤ m) (h : BoundedGoodBoxes m k η) :
    (fun x : ℕ => (x:ℝ)^(((m:ℝ)-η)/(k:ℝ))) =O[atTop]
      (fun x : ℕ => (f k m x:ℝ)) := by
  obtain ⟨C,hC,M,hM⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hM
  let D : ℝ := (m:ℝ) * 2^k
  let e : ℝ := ((m:ℝ)-η)/(k:ℝ)
  have he : 0 ≤ e := by unfold e; exact div_nonneg (sub_nonneg.mpr hη) (by positivity)
  have hD : 0 ≤ D := by unfold D; positivity
  apply IsBigO.of_bound (D^e*C*(M:ℝ))
  filter_upwards [choose_scale k m N hk hm] with x hx
  obtain ⟨P,hP,hP0,hlo,hhi⟩ := hx
  obtain ⟨S,hS,hsize,hf⟩ := hN P hP
  have hFib : S.card ≤ M * (S.image (value k)).card := by
    apply Finset.card_le_mul_card_image_of_maps_to (fun _ ha => mem_image_of_mem _ ha) M
    intro n _
    exact hf n
  have hRep := image_bound_of_weak_box hS hlo
  have hboundN := hFib.trans (Nat.mul_le_mul_left M hRep)
  have hbound : (S.card:ℝ) ≤ (M:ℝ)*(f k m x:ℝ) := by exact_mod_cast hboundN
  have hX : (x:ℝ) ≤ D*(P:ℝ)^k := by unfold D; exact_mod_cast hhi
  have hr := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ x) hX he
  rw [Real.mul_rpow hD (by positivity), ← Real.rpow_natCast_mul (by positivity),
      show (k:ℝ)*e = (m:ℝ)-η by unfold e; field_simp] at hr
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Nat.abs_cast]
  refine hr.trans ((mul_le_mul_of_nonneg_left
    (hsize.trans (mul_le_mul_of_nonneg_left hbound hC.le)) (by positivity)).trans_eq ?_)
  ring

theorem critical_of_bounded_good_boxes {k : ℕ} (hk : 0 < k)
    (h : ∀ η : ℝ, 0 < η → η ≤ k → BoundedGoodBoxes k k η)
    (ε : ℝ) (hε : 0 < ε) :
    (fun x : ℕ => (x:ℝ)^(1-ε)) =O[atTop] (fun x : ℕ => (f k k x:ℝ)) := by
  let η : ℝ := min 1 ((k:ℝ)*ε)
  have hη : 0 < η := by unfold η; positivity
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hηk : η ≤ k := (min_le_left _ _).trans hk1
  refine IsBigO.trans ?_ (lower_of_bounded_good_boxes hk hk hηk (h η hη hηk))
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1:ℕ)] with x hx
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    one_mul]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx)
  rw [le_div_iff₀ (by positivity)]
  have he : η ≤ (k:ℝ)*ε := min_le_right _ _
  nlinarith

#print axioms lower_of_bounded_good_boxes
#print axioms critical_of_bounded_good_boxes
end JSP269

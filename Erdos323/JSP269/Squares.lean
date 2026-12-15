/-
JSP 269 / Erdős 323. An unconditional verification of the signed
estimate for exponent two, by a divisor injection.
-/
import JSP269.Targets
import JSP784.Tau

noncomputable section
open Finset Filter Real Asymptotics
open scoped Classical
namespace JSP269

private theorem square_diff {x y b t : ℕ} (h : t^2 + x^2 = y^2 + b) :
    ((x:ℤ)+y)*(x-y : ℤ) = (b:ℤ) - (t:ℤ)^2 := by
  have he : (t:ℤ)^2 + (x:ℤ)^2 = (y:ℤ)^2 + b := by exact_mod_cast h
  nlinarith

private theorem square_divisor {P b t : ℕ} :
    ∃ n : ℕ, n ≤ P^2 ∧
    (((box P 1) ×ˢ range P).filter fun z =>
      t^2 + value 2 z.1 = z.2^2 + b ∧ z.2 ∉ ({z.1 0} : Finset ℕ)).card ≤ n.divisors.card := by
  let T := ((box P 1) ×ˢ range P).filter fun z =>
    t^2 + value 2 z.1 = z.2^2 + b ∧ z.2 ∉ ({z.1 0} : Finset ℕ)
  let a := (b:ℤ) - (t:ℤ)^2
  have key (z) (h : z ∈ T) :
      ((z.1 0:ℤ)+z.2)*(z.1 0-z.2 : ℤ) = a ∧ z.2 ≠ z.1 0 := by
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp h
    exact ⟨square_diff (by simpa [value] using h₁), by simpa using h₂⟩
  change ∃ n : ℕ, n ≤ P^2 ∧ T.card ≤ n.divisors.card
  rcases T.eq_empty_or_nonempty with he|⟨z,hz⟩
  · exact ⟨0,by simp,by simp [he]⟩
  have ha := (key z hz).1
  have hn := (key z hz).2
  have ha0 : a ≠ 0 := by
    rw [← ha]
    exact mul_ne_zero (by omega) (by omega)
  refine ⟨a.natAbs,?_,?_⟩
  · obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hz).1
    have u : (z.1 0:ℤ)^2 ≤ (P:ℤ)^2 := by
      exact_mod_cast Nat.pow_le_pow_left (mem_range.mp (Fintype.mem_piFinset.mp hx 0)).le 2
    have v : (z.2:ℤ)^2 ≤ (P:ℤ)^2 := by
      exact_mod_cast Nat.pow_le_pow_left (mem_range.mp hy).le 2
    have hh : |a| ≤ (P:ℤ)^2 := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (z.1 0:ℤ),sq_nonneg (z.2:ℤ)]
    rw [← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  · apply card_le_card_of_injOn (fun z => z.1 0 + z.2)
    · intro w hw
      refine Nat.mem_divisors.mpr ⟨?_,Int.natAbs_ne_zero.mpr ha0⟩
      rw [← (key w hw).1,Int.natAbs_mul,← Nat.cast_add,Int.natAbs_natCast]
      exact dvd_mul_right _ _
    · intro v hv w hw he
      change v.1 0 + v.2 = w.1 0 + w.2 at he
      have hi := (key v hv).1.trans (key w hw).1.symm
      have hh : (v.1 0:ℤ)+v.2 = (w.1 0:ℤ)+w.2 := by exact_mod_cast he
      rw [hh] at hi
      have hne := (key w hw).2
      have hdiff := mul_left_cancel₀ (by omega : (w.1 0:ℤ)+w.2 ≠ 0) hi
      refine Prod.ext ?_ (by omega)
      funext j
      rw [Subsingleton.elim j 0]
      omega

theorem squares : SignedEstimate 0 := by
  intro δ hδ
  obtain ⟨K,hK,ht⟩ := Erdos943.tau_bound (δ/8) (by positivity)
  have hh : Tendsto (fun P : ℕ => (P:ℝ)^(δ/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < δ/2)).comp tendsto_natCast_atTop_atTop
  refine ⟨1,?_⟩
  filter_upwards [hh.eventually (eventually_ge_atTop K)] with P hP
  refine ⟨⌊(P:ℝ)^δ⌋₊,Nat.floor_le (by positivity),⟨{
    S := box P 1
    inside := Subset.rfl
    many := by simp [box_card]; omega
    R := fun x => {x 0}
    small := by simp
    bound := ?_ }⟩⟩
  intro b t _
  obtain ⟨n,hn,hn'⟩ := square_divisor (P:=P) (b:=b) (t:=t)
  refine hn'.trans ?_
  rcases n.eq_zero_or_pos with rfl|hn0
  · simp
  apply Nat.le_floor
  apply le_trans (ht n hn0)
  have h := Real.rpow_le_rpow (Nat.cast_nonneg n)
    (by exact_mod_cast hn : (n:ℝ) ≤ (P:ℝ)^2) (by positivity : 0 ≤ δ/8)
  refine (mul_le_mul hP (pow_le_pow_left₀ (by positivity) h 2)
    (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_add' (by positivity) (by push_cast; linarith)]
  congr 1
  push_cast
  ring

theorem critical_two (ε : ℝ) (hε : 0 < ε) :
    (fun (x : ℕ) ↦ (x : ℝ) ^ (1 - ε)) =O[atTop]
      (fun (x : ℕ) ↦ (f 2 2 x : ℝ)) := critical_of_estimate squares ε hε

#print axioms JSP269.critical_two
end JSP269


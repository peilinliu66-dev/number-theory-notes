/-
Erdős problem 323.  The two lower bounds, without additional hypotheses.
Use only the selected positive boxes as witnesses for the original count
of sums of powers with arbitrary nonnegative summands.
-/
import JSP269.FromDW
import JSP269.FinalTransferDot
import JSP269.ShortFlagSieve
import JSP269.Uniform

noncomputable section
open Filter Finset Asymptotics
open scoped Classical

namespace JSP269

theorem bounded_good_boxes {m k : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k)
    {η : ℝ} (hη : 0 ≤ η) (hcrit : m = k → 0 < η) :
    BoundedGoodBoxes m k η := by
  obtain ⟨δ,C,hδ,hC,hS⟩ := sieve323 m k hm hmk η hη hcrit
  obtain ⟨M,hM⟩ := Vertical.level_bound m (show 0 < k by omega) hδ
  refine ⟨C,hC,M,?_⟩
  filter_upwards [hS,eventually_ge_atTop m] with P hP hmP
  obtain ⟨B,S,hB,hsize,hrow⟩ := hP
  refine ⟨S,fun x hx i => ((hrow x hx).1 i).2.trans (hB i).2,hsize,fun n => ?_⟩
  apply hM P (by omega) hmP B _ n
  refine ⟨hB,fun x hx => ?_⟩
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  exact ⟨hrow x hx,hn⟩

/-- Erdős 323: the near-linear bound at, and the sharp exponent below, the critical arity. -/
theorem erdos_323 :
    (∀ k ≥ 1, ∀ ε > (0 : ℝ),
      (fun (x : ℕ) ↦ (x : ℝ) ^ (1 - ε)) =O[atTop] (fun (x : ℕ) ↦ (f k k x : ℝ))) ∧
    (∀ k m : ℕ, 1 ≤ m → m < k →
      (fun (x : ℕ) ↦ (x : ℝ) ^ ((m : ℝ) / (k : ℝ))) =O[atTop] (fun (x : ℕ) ↦ (f k m x : ℝ))) := by
  constructor
  · intro k hk ε hε
    by_cases hk1 : k = 1
    · subst k; exact critical_one ε hε
    exact critical_of_bounded_good_boxes hk
      (fun _ he _ => bounded_good_boxes (by omega) le_rfl he.le (fun _ => he)) ε hε
  · intro k m hm hmk
    by_cases hm1 : m = 1
    · subst m; simpa using singles (show 0 < k by omega)
    have h := bounded_good_boxes (show 2 ≤ m by omega) hmk.le
      (show (0:ℝ) ≤ 0 by exact le_rfl) (fun he => (hmk.ne he).elim)
    simpa using lower_of_bounded_good_boxes hm (show 0 < k by omega) (by positivity) h

#print axioms JSP269.erdos_323
end JSP269

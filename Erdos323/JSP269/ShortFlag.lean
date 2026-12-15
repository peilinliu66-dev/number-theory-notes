/-
Finite core of the short-kernel sieve. Single-slot losses telescope on the
actual tuples. The distinguished axis i₀ is not sieved and may have a
smaller side length. The number of windows L+1 may be arbitrarily large.
-/
import JSP269.ShortFlagReach
noncomputable section
open Finset Module
open scoped Classical
namespace JSP269.ShortFlag
variable {m r j : ℕ} {B x y : Fin m → ℕ} {D T U : ℝ} {i : Fin m}

variable {L C : ℕ} {S : Finset (Fin m → ℕ)}

/-- Actual reachable tuples at depth t, with one fixed stable flag index j. -/
def layer (r j C : ℕ) (i : Fin m) (B : Fin m → ℕ) (D T U : ℝ)
    (S : Finset (Fin m → ℕ)) (p : Fin (L+1) → (Fin m → ℕ) → ℕ)
    (t : ℕ) :=
  S.filter (fun x => stable r B D T x j ∧ reaches r j C i B D T U S p t x)

theorem fixed_axis {p : Fin (L+1) → (Fin m → ℕ) → ℕ}
    (hB : ∀ u, 1 ≤ B u) (hD : 1 ≤ D) (hT : 1 ≤ T) (hU : 1 < U)
    (hS : ∀ x ∈ S, ∀ u, 0 < x u ∧ x u ≤ B u) (hj : j ≤ m)
    (hp : ∀ t x, x ∈ S → (p t x).Prime ∧ p t x ∣ x i ∧
      U ≤ (p t x : ℝ) ∧ (p t x : ℝ) ≤ T)
    (hsep : ∀ t t', t ≠ t' → ∀ x ∈ S, ∀ y ∈ S, p t x ≠ p t' y)
    (hdet : (m.factorial : ℝ) * (∏ u, ((B u:ℝ) * (D * (T^r)^m))) <
            (U^(L+1))^r * ((B i:ℝ)*(D*(T^r)^m))) :
    ((layer r j C i B D T U S p 0).card : ℝ) * U ≤
      ((L:ℝ)+1)*C*(∏ u, (B u:ℝ)) := by
  let A := layer r j C i B D T U S p
  have stepBound (t : Fin (L+1)) :
      (((A t.val) \ (A (t.val+1))).card : ℝ) * U ≤ (C:ℝ) * (∏ u, (B u:ℝ)) := by
    have sub : (A t.val) \ (A (t.val+1)) ⊆ S :=
      sdiff_subset.trans (filter_subset _ _)
    refine peel (p := p t) (i := i) hU (fun x hx => hS x (sub hx))
      (fun x hx => ⟨(hp t x (sub hx)).1,(hp t x (sub hx)).2.1,(hp t x (sub hx)).2.2.1⟩) ?_
    intro x hx
    have hx' := mem_filter.mp (mem_sdiff.mp hx).1
    obtain ⟨Z,hZ,hC,hs⟩ := step hp hsep hU t hx'.1 hx'.2.2
    refine ⟨Z,hZ,hC,?_⟩
    intro y hy he
    by_contra hn
    obtain ⟨hy,hn'⟩ := mem_sdiff.mp hy
    obtain ⟨hys,hst,_⟩ := mem_filter.mp hy
    exact hn' (mem_filter.mpr ⟨hys,hst,hs y hys hst he hn⟩)
  have sumBound : ∀ t ≤ L+1, ((A 0).card : ℝ) * U ≤
      ((A t).card : ℝ) * U + (t:ℝ)*C*(∏ u, (B u:ℝ)) := by
    intro t ht
    induction t with
    | zero => simp
    | succ n ih =>
      have hle := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card_sdiff_add_card (s := A n) (t := A (n+1))))
        (le_trans zero_le_one hU.le)
      rw [Nat.cast_add,add_mul] at hle
      have hcost := stepBound ⟨n,ht⟩
      dsimp only at hcost
      refine (ih (by omega)).trans ?_
      rw [Nat.cast_succ]
      linear_combination hle + hcost
  have last : A (L+1) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,_,hfin⟩ := mem_filter.mp hx
    exact finish hB hD hT hU (hS x hx i).1 hj hdet hfin
  have h := sumBound (L+1) le_rfl
  rw [last,card_empty,Nat.cast_zero,zero_mul,zero_add,Nat.cast_succ] at h
  exact h

/-- Absolute bound on short-kernel tuples. No hypothesis on primitivity,
no minimum-density condition on S, no coprimality between different axes. -/
theorem count (i₀ : Fin m) (p : Fin (L+1) → (Fin m → ℕ) → Fin m → ℕ)
    (hB : ∀ i, 1 ≤ B i) (hD : 1 ≤ D) (hT : 1 ≤ T) (hU : 1 < U)
    (hS : ∀ x ∈ S, ∀ i, 0 < x i ∧ x i ≤ B i)
    (hp : ∀ t x, x ∈ S → ∀ i, i ≠ i₀ → (p t x i).Prime ∧ p t x i ∣ x i ∧
      U ≤ (p t x i : ℝ) ∧ (p t x i : ℝ) ≤ T)
    (hsep : ∀ t t', t ≠ t' → ∀ x ∈ S, ∀ y ∈ S, ∀ i, i ≠ i₀ → p t x i ≠ p t' y i)
    (hdet : ∀ i, i ≠ i₀ → (m.factorial : ℝ) * (∏ u, ((B u:ℝ) * (D * (T^r)^m))) <
      (U^(L+1))^r * ((B i:ℝ)*(D*(T^r)^m)))
    (havoid : ∀ i, i ≠ i₀ → (B i:ℝ)*((B i:ℝ)*D) < U^(C+1)) :
    ((S.filter (Bad r B D)).card : ℝ) * U ≤ (m:ℝ)*(m+1)*(L+1)*C*(∏ i, (B i:ℝ)) := by
  let A : Fin m × Fin (m+1) → Finset (Fin m → ℕ) := fun a =>
    if a.1 = i₀ then ∅ else layer r a.2.val C a.1 B D T U S (fun t x => p t x a.1) 0
  have bound (a : Fin m × Fin (m+1)) :
      ((A a).card : ℝ) * U ≤ ((L:ℝ)+1)*C*(∏ i, (B i:ℝ)) := by
    by_cases ha : a.1 = i₀
    · simp only [A,ite_eq_left ha,card_empty,Nat.cast_zero,zero_mul]
      positivity
    · simp only [A,ite_eq_right ha]
      exact fixed_axis hB hD hT hU hS (Nat.le_of_lt_succ a.2.isLt)
        (fun t x hx => hp t x hx a.1 ha)
        (fun t t' hne x hx y hy => hsep t t' hne x hx y hy a.1 ha) (hdet a.1 ha)
  have cover : S.filter (Bad r B D) ⊆ univ.biUnion A := by
    intro x hx
    obtain ⟨hx,w,hw,he,hb⟩ := mem_filter.mp hx
    obtain ⟨i,hi,ha⟩ := long_active i₀ (hS x hx i₀).1 hw he
    obtain ⟨j,hj⟩ := some_stable hD hT r B x
    refine mem_biUnion.mpr ⟨(i,j),mem_univ _,?_⟩
    simp only [A,ite_eq_right hi]
    exact mem_filter.mpr ⟨hx,hj,start hD hT (hS x hx i) (havoid i hi) ha he hb⟩
  have hsum : (S.filter (Bad r B D)).card ≤ ∑ a, (A a).card :=
    (card_le_card cover).trans card_biUnion_le
  calc
    _ ≤ ((∑ a, (A a).card : ℕ) : ℝ) * U :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsum) (le_trans zero_le_one hU.le)
    _ ≤ ∑ _a : Fin m × Fin (m+1), ((L:ℝ)+1)*C*(∏ i, (B i:ℝ)) := by
      rw [Nat.cast_sum,sum_mul]
      exact sum_le_sum fun a _ => bound a
    _ = _ := by simp [Fintype.card_prod]; ring

end JSP269.ShortFlag


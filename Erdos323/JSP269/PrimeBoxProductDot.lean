/- Assemble independent actual long-axis boxes with one unrestricted positive short axis. -/
import JSP269.PrimeBoxesDot

open Finset
noncomputable section
namespace JSP269.PrimeBoxesDot

def mixedBox {m : ℕ} (i₀ : Fin m) (B : Fin m → ℕ) (S : Finset ℕ) :
    Finset (Fin m → ℕ) :=
  Fintype.piFinset (fun i => if i = i₀ then Icc 1 (B i) else S)

def mixedDensity {m : ℕ} (i₀ : Fin m) (c : ℝ) : ℝ :=
  ∏ i : Fin m, if i = i₀ then 1 else c

lemma mixedDensity_pos {m : ℕ} (i₀ : Fin m) {c : ℝ} (hc : 0 < c) :
    0 < mixedDensity i₀ c := by
  unfold mixedDensity
  refine Finset.prod_pos fun i _ => ?_
  split_ifs <;> positivity

theorem mixedBox_mass {m P₀ : ℕ} (i₀ : Fin m) (B : Fin m → ℕ) (S : Finset ℕ)
    {c : ℝ} (hc : 0 < c) (hB : ∀ i, i ≠ i₀ → B i = P₀)
    (hS : c * (P₀:ℝ) ≤ S.card) :
    mixedDensity i₀ c * (∏ i, (B i:ℝ)) ≤ ((mixedBox i₀ B S).card : ℝ) := by
  unfold mixedBox mixedDensity
  rw [Fintype.card_piFinset, Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · split_ifs <;> positivity
  · by_cases hi : i = i₀
    · simp [hi, Nat.card_Icc]
    · simpa [hi, hB i hi] using hS

lemma mem_mixedBox_long {m : ℕ} {i₀ : Fin m} {B : Fin m → ℕ} {S : Finset ℕ}
    {x : Fin m → ℕ} (hx : x ∈ mixedBox i₀ B S) {i : Fin m} (hi : i ≠ i₀) :
    x i ∈ S := by
  simpa [hi] using (Fintype.mem_piFinset.mp hx i)

theorem mixedBox_pos_bounds {m : ℕ} {i₀ : Fin m} {B : Fin m → ℕ} {S : Finset ℕ}
    (hS : ∀ v ∈ S, ∀ i ≠ i₀, 0 < v ∧ v ≤ B i)
    {x : Fin m → ℕ} (hx : x ∈ mixedBox i₀ B S) : ∀ i, 0 < x i ∧ x i ≤ B i := by
  intro i
  by_cases hi : i = i₀
  · have h := Fintype.mem_piFinset.mp hx i
    have h' : 1 ≤ x i ∧ x i ≤ B i := by simpa [hi, Finset.mem_Icc] using h
    exact ⟨by omega, h'.2⟩
  · exact hS _ (mem_mixedBox_long hx hi) _ hi

#print axioms mixedBox_mass
#print axioms mixedBox_pos_bounds
/-- The short-flag sieve's exact finite box and separated-prime interface. -/
theorem mixed_box_with_factors {m L J Q A₀ B₀ : ℕ}
    (i₀ : Fin m) (B : Fin m → ℕ) (a b : Fin L → ℕ)
    (hB : ∀ i, i ≠ i₀ → B i = 16^(Q*J))
    (h0 : ∀ t, A₀ ≤ a t) (h1 : ∀ t, b t ≤ B₀)
    (hsep : ∀ t t', t < t' → b t ≤ a t')
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hS : c * ((16^(Q*J) : ℕ):ℝ) ≤
      ((represented (16^(Q*J)) (powerWindows a b J)).card : ℝ)) :
    ∃ S : Finset (Fin m → ℕ), ∃ p : Fin L → (Fin m → ℕ) → Fin m → ℕ,
      c^m * (∏ i : Fin m, (B i : ℝ)) ≤ (S.card : ℝ) ∧
      (∀ x ∈ S, ∀ i, 0 < x i ∧ x i ≤ B i) ∧
      (∀ t x, x ∈ S → ∀ i, i ≠ i₀ →
        (p t x i).Prime ∧ p t x i ∣ x i ∧
          ((16^(A₀*J) : ℕ):ℝ) ≤ (p t x i : ℝ) ∧
          (p t x i : ℝ) ≤ ((16^(B₀*J) : ℕ):ℝ)) ∧
      (∀ t t', t ≠ t' → ∀ x ∈ S, ∀ y ∈ S, ∀ i,
        i ≠ i₀ → p t x i ≠ p t' y i) := by
  classical
  let D := represented (16^(Q*J)) (powerWindows a b J)
  let S := mixedBox i₀ B D
  have hp0 (t : Fin L) (v : ℕ) (hv : v ∈ powerWindows a b J t) :
      v.Prime := (prime_mem_window hv).1
  have ho (t : Fin L) (x : Fin m → ℕ) (i : Fin m) (hx : x ∈ S) (hi : i ≠ i₀) :
      ∃ v ∈ powerWindows a b J t, v ∣ x i :=
    (mem_represented hp0 (mem_mixedBox_long hx hi)).2.2 t
  let p (t : Fin L) (x : Fin m → ℕ) (i : Fin m) : ℕ :=
    if h : x ∈ S ∧ i ≠ i₀ then (ho t x i h.1 h.2).choose else 1
  have hpp (t : Fin L) (x : Fin m → ℕ) (i : Fin m) (hx : x ∈ S) (hi : i ≠ i₀) :
      p t x i ∈ powerWindows a b J t ∧ p t x i ∣ x i := by
    unfold p
    rw [dif_pos ⟨hx,hi⟩]
    exact (ho t x i hx hi).choose_spec
  refine ⟨S,p,?_,?_,?_,?_⟩
  · have hmass := mixedBox_mass i₀ B D hc hB hS
    have hpc : c^m ≤ mixedDensity i₀ c := by
      unfold mixedDensity
      simpa using (Finset.prod_le_prod₀ (s := (univ : Finset (Fin m)))
        (f := fun _ => c) (g := fun i => if i=i₀ then 1 else c)
        (fun _ _ => hc.le) (fun i _ => by split_ifs <;> linarith))
    exact (mul_le_mul_of_nonneg_right hpc (by positivity)).trans hmass
  · apply mixedBox_pos_bounds
    intro v hv i hi
    obtain ⟨hpv,hub,_⟩ := mem_represented hp0 hv
    rw [hB i hi]
    exact ⟨hpv,hub⟩
  · intro t x hx i hi
    obtain ⟨hh,hd⟩ := hpp t x i hx hi
    obtain ⟨hprime,hl,hu⟩ := prime_mem_window hh
    have hlo : (16:ℕ)^(A₀*J) ≤ p t x i :=
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right J (h0 t))).trans hl.le
    have hhi : p t x i ≤ (16:ℕ)^(B₀*J) :=
      hu.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right J (h1 t)))
    exact ⟨hprime,hd,by exact_mod_cast hlo,by exact_mod_cast hhi⟩
  · intro t t' htt x hx y hy i hi hEq
    have hx' := (hpp t x i hx hi).1
    have hy' := (hpp t' y i hy hi).1
    rcases lt_or_gt_of_ne htt with h | h
    · rw [← hEq] at hy'
      exact (Finset.disjoint_left.mp (prime_windows_disjoint (hsep _ _ h))) hx' hy'
    · rw [hEq] at hx'
      exact (Finset.disjoint_left.mp (prime_windows_disjoint (hsep _ _ h))) hy' hx'

#print axioms mixed_box_with_factors

end JSP269.PrimeBoxesDot

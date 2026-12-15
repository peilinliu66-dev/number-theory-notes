/- Positive-density factor representations for the short-flag sieve.
This file counts actual integer slots; it does not assume distinct representations. -/
import JSP269.PrimeBandsDot
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log

open Finset
noncomputable section
namespace JSP269.PrimeBoxesDot

def letterProduct {L : ℕ} (h : Fin L → ℕ) : ℕ := ∏ i, h i

def factorReps {L : ℕ} (B : ℕ) (p : Fin L → Finset ℕ) :
    Finset ((Fin L → ℕ) × ℕ) :=
  (Fintype.piFinset p).biUnion (fun h => (range (B / letterProduct h)).image (fun a => (h,a)))

def represented {L : ℕ} (B : ℕ) (p : Fin L → Finset ℕ) : Finset ℕ :=
  (factorReps B p).image (fun w => (w.2+1) * letterProduct w.1)

lemma half_div_le (B H : ℕ) (hH : 0 < H) (hsize : 2*H ≤ B) :
    (B:ℝ) / (2*(H:ℝ)) ≤ (B / H : ℕ) := by
  have hQ : 1 ≤ B / H := (Nat.le_div_iff_mul_le hH).2 (by omega)
  have hRem := Nat.mod_lt B hH
  have hEq := Nat.div_add_mod B H
  have hB : B ≤ 2*H*(B/H) := by
    nlinarith [Nat.mul_le_mul_left H hQ]
  apply (div_le_iff₀ (by positivity)).2
  exact_mod_cast (show B ≤ (B/H)*(2*H) by simpa [mul_comm] using hB)

lemma factorReps_card {L : ℕ} (B : ℕ) (p : Fin L → Finset ℕ) :
    (factorReps B p).card = ∑ h ∈ Fintype.piFinset p, B / letterProduct h := by
  classical
  unfold factorReps
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ hh => (Prod.mk.inj hh).2),
       Finset.card_range]
  · intro h hh h' hh' hne
    refine Finset.disjoint_left.mpr fun w hw hw' => ?_
    obtain ⟨a, _, he⟩ := Finset.mem_image.mp hw
    obtain ⟨a', _, he'⟩ := Finset.mem_image.mp hw'
    exact hne ((Prod.mk.inj (he.trans he'.symm)).1)

theorem factorReps_mass {L : ℕ} (B : ℕ) (p : Fin L → Finset ℕ)
    (hprime : ∀ i, ∀ a ∈ p i, a.Prime)
    (hsize : ∀ h ∈ Fintype.piFinset p, 2*letterProduct h ≤ B) :
    (B : ℝ)/2 * (∏ i, ∑ a ∈ p i, (a : ℝ)⁻¹) ≤
      ((factorReps B p).card : ℝ) := by
  classical
  rw [factorReps_card, Nat.cast_sum, Finset.prod_univ_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun h hh => ?_
  have hHp : 0 < letterProduct h := by
    unfold letterProduct
    exact Finset.prod_pos (fun i _ => (hprime i (h i) ((Fintype.mem_piFinset.mp hh) i)).pos)
  have hh' := half_div_le B _ hHp (hsize h hh)
  rw [Finset.prod_inv_distrib, ← Nat.cast_prod]
  change (B:ℝ)/2 * ((letterProduct h:ℕ):ℝ)⁻¹ ≤ (B / letterProduct h : ℕ)
  have hcast : (letterProduct h : ℝ) ≠ 0 := by positivity
  convert hh' using 1
  field_simp

#print axioms factorReps_mass
def largeFactors (T x : ℕ) : Finset ℕ :=
  x.primeFactors.filter (fun p => T ≤ p)

lemma largeFactors_card {T x B K : ℕ} (hT : 1 < T) (hx : 0 < x)
    (hxB : x ≤ B) (hBK : B < T^(K+1)) :
    (largeFactors T x).card ≤ K := by
  let S := largeFactors T x
  have hsub : S ⊆ x.primeFactors := Finset.filter_subset _ _
  have hp : T^S.card ≤ ∏ p ∈ S, p := by
    simpa using (Finset.prod_le_prod' (fun p hp => (Finset.mem_filter.mp hp).2) :
      (∏ _p ∈ S, T) ≤ ∏ p ∈ S, p)
  have hd : (∏ p ∈ S, p) ∣ x :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd x)
  by_contra h
  change ¬ S.card ≤ K at h
  have hK : K+1 ≤ S.card := by omega
  exact (not_le_of_gt hBK)
    ((Nat.pow_le_pow_right (by omega) hK).trans (hp.trans ((Nat.le_of_dvd hx hd).trans hxB)))

lemma mem_factorReps {L B : ℕ} {p : Fin L → Finset ℕ}
    {w : (Fin L → ℕ) × ℕ} (hw : w ∈ factorReps B p) :
    w.1 ∈ Fintype.piFinset p ∧ w.2 < B / letterProduct w.1 := by
  classical
  unfold factorReps at hw
  obtain ⟨h,hh,hwt⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hwt
  subst w
  exact ⟨hh, Finset.mem_range.mp ha⟩

lemma represented_fiber_le {L B T K x : ℕ} {p : Fin L → Finset ℕ}
    (hT : 1 < T) (hBK : B < T^(K+1))
    (hprime : ∀ i a, a ∈ p i → a.Prime)
    (hTbound : ∀ i a, a ∈ p i → T ≤ a) :
    ((factorReps B p).filter (fun w => (w.2+1)*letterProduct w.1=x)).card ≤ K^L := by
  classical
  let S := (factorReps B p).filter (fun w => (w.2+1)*letterProduct w.1=x)
  by_cases hs : S.Nonempty
  · obtain ⟨w,hw⟩ := hs
    obtain ⟨hwr,he⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwp,hwB⟩ := mem_factorReps hwr
    have hp0 : 0 < letterProduct w.1 :=
      Finset.prod_pos (fun i _ => (hprime i (w.1 i) (Fintype.mem_piFinset.mp hwp i)).pos)
    have hx : 0 < x := he ▸ Nat.mul_pos (Nat.succ_pos _) hp0
    have hxB : x ≤ B := by
      rw [← he]
      exact (Nat.le_div_iff_mul_le hp0).mp (by omega)
    have hcard : S.card ≤ (Fintype.piFinset (fun _ : Fin L => largeFactors T x)).card := by
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro z hz
        obtain ⟨hzr,hez⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzp,_⟩ := mem_factorReps hzr
        apply Fintype.mem_piFinset.mpr
        intro i
        have hip := Fintype.mem_piFinset.mp hzp i
        have hd : z.1 i ∣ x := by
          rw [← hez, letterProduct]
          exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans (dvd_mul_left _ _)
        exact Finset.mem_filter.mpr ⟨(Nat.mem_primeFactors.mpr
          ⟨hprime i _ hip,hd,hx.ne'⟩),hTbound i _ hip⟩
      · intro z hz w' hw' hze
        obtain ⟨hzr,hez⟩ := Finset.mem_filter.mp hz
        obtain ⟨hwr',hew⟩ := Finset.mem_filter.mp hw'
        obtain ⟨hzp,_⟩ := mem_factorReps hzr
        have hh0 : letterProduct z.1 ≠ 0 := (Finset.prod_pos
          (fun i _ => (hprime i (z.1 i) (Fintype.mem_piFinset.mp hzp i)).pos)).ne'
        have hmul := hez.trans hew.symm
        change z.1 = w'.1 at hze
        rw [← hze] at hmul
        exact Prod.ext hze (Nat.succ.inj (mul_right_cancel₀ hh0 hmul))
    refine hcard.trans ?_
    rw [Fintype.card_piFinset_const]
    exact Nat.pow_le_pow_left (largeFactors_card hT hx hxB hBK) _
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simpa [S, hempty]

theorem represented_mass {L B T K : ℕ} (p : Fin L → Finset ℕ)
    (hT : 1 < T) (hBK : B < T^(K+1))
    (hprime : ∀ i a, a ∈ p i → a.Prime)
    (hTbound : ∀ i a, a ∈ p i → T ≤ a)
    (hsize : ∀ h ∈ Fintype.piFinset p, 2*letterProduct h ≤ B) :
    (B : ℝ)/2 * (∏ i, ∑ a ∈ p i, (a : ℝ)⁻¹) ≤
    ((K^L : ℕ) : ℝ) * ((represented B p).card : ℝ) := by
  have hr : (factorReps B p).card ≤ K^L * (represented B p).card := by
    apply Finset.card_le_mul_card_image_of_maps_to (fun _ h => Finset.mem_image_of_mem _ h) (K^L)
    intro b _
    exact represented_fiber_le hT hBK hprime hTbound
  exact (factorReps_mass B p hprime hsize).trans (by exact_mod_cast hr)

#print axioms represented_mass

lemma mem_represented {L B x : ℕ} {p : Fin L → Finset ℕ}
    (hprime : ∀ i a, a ∈ p i → a.Prime) (hx : x ∈ represented B p) :
    0 < x ∧ x ≤ B ∧ ∀ i, ∃ h ∈ p i, h ∣ x := by
  classical
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hx
  obtain ⟨hwp,hwB⟩ := mem_factorReps hw
  have hH : 0 < letterProduct w.1 :=
    Finset.prod_pos fun i _ => (hprime i _ (Fintype.mem_piFinset.mp hwp i)).pos
  rw [← he]
  refine ⟨Nat.mul_pos (Nat.succ_pos _) hH,
    (Nat.le_div_iff_mul_le hH).mp (by omega), ?_⟩
  intro i
  exact ⟨w.1 i, Fintype.mem_piFinset.mp hwp i,
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans (dvd_mul_left _ _)⟩

def powerWindows {L : ℕ} (a b : Fin L → ℕ) (J : ℕ) (i : Fin L) : Finset ℕ :=
  Nat.primesLE (16^(b i * J)) \ Nat.primesLE (16^(a i * J))

theorem geometric_prime_box {L q : ℕ} (a b : Fin L → ℕ)
    (ha : ∀ i, 1 ≤ a i) (hab : ∀ i, a i < b i) (hsumb : ∑ i, b i < q) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ J : ℕ in Filter.atTop,
        c * (16^(q*J) : ℕ) ≤
          ((represented (16^(q*J)) (powerWindows a b J)).card : ℝ) := by
  classical
  let g : Fin L → ℝ := fun i => ((b i - a i : ℕ):ℝ) / (16*(b i:ℝ))
  have hg (i : Fin L) : 0 < g i := by
    have hi := hab i
    have hnum : 0 < ((b i-a i:ℕ):ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hi)
    have hden : 0 < (b i : ℝ) := by exact_mod_cast (show 0 < b i by omega)
    unfold g
    exact div_pos hnum (by positivity)
  let c : ℝ := (∏ i, g i) / (2*((q^L : ℕ):ℝ))
  have hq : 0 < q := Nat.zero_lt_of_lt hsumb
  have hc : 0 < c := by
    unfold c
    have hp : 0 < ∏ i, g i := Finset.prod_pos (fun i _ => hg i)
    positivity
  refine ⟨c,hc,?_⟩
  have hharm : ∀ᶠ J : ℕ in Filter.atTop, ∀ i,
      g i ≤ ∑ h ∈ powerWindows a b J i, (h:ℝ)⁻¹ := by
    rw [Filter.eventually_all]
    intro i
    filter_upwards [PrimeBandsDot.prime_power_band (ha i) (hab i)] with J hJ
    unfold powerWindows
    rw [Finset.sum_sdiff_eq_sub
      (Nat.primesLE_mono (Nat.pow_le_pow_right (by norm_num : 0 < (16:ℕ))
        (Nat.mul_le_mul_right J (hab i).le)))]
    exact hJ
  filter_upwards [hharm, Filter.eventually_ge_atTop (1:ℕ)] with J hJ hJ1
  let B : ℕ := 16^(q*J)
  have hJ0 : 0 < J := by omega
  have hp (i : Fin L) (v : ℕ) (hv : v ∈ powerWindows a b J i) : v.Prime :=
    (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hv).1).2
  have hT (i : Fin L) (v : ℕ) (hv : v ∈ powerWindows a b J i) : 16^J ≤ v := by
    have hvp := hp i v hv
    have hgt : 16^(a i*J) < v := by
      have hh := (Finset.mem_sdiff.mp hv).2
      rw [Nat.mem_primesLE] at hh
      exact lt_of_not_ge (fun h => hh ⟨h,hvp⟩)
    refine (Nat.pow_le_pow_right (by norm_num : 0 < (16:ℕ)) ?_).trans hgt.le
    simpa using (Nat.mul_le_mul_right J (ha i))
  have hsize : ∀ h ∈ Fintype.piFinset (powerWindows a b J), 2*letterProduct h ≤ B := by
    intro h hh
    have hprod : letterProduct h ≤ ∏ i, (16:ℕ)^(b i*J) := by
      apply Finset.prod_le_prod'
      intro i _
      exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp hh i)).1).1
    have he : (∏ i : Fin L, (16:ℕ)^(b i*J)) = 16^((∑ i,b i)*J) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.sum_mul]
    rw [he] at hprod
    calc
      2*letterProduct h ≤ 16*16^((∑ i,b i)*J) :=
        Nat.mul_le_mul (by norm_num) hprod
      _ = 16^((∑ i,b i)*J+1) := by rw [pow_succ, mul_comm]
      _ ≤ B := by
        apply Nat.pow_le_pow_right (by norm_num)
        calc
          (∑ i,b i)*J+1 ≤ (∑ i,b i)*J+J := by omega
          _ = ((∑ i, b i)+1)*J := by ring
          _ ≤ q*J := Nat.mul_le_mul_right J (by omega)
  have hT1 : 1 < (16:ℕ)^J := one_lt_pow₀ (by norm_num) (by omega)
  have hBK : B < ((16:ℕ)^J)^(q+1) := by
    unfold B
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by norm_num)
    rw [Nat.mul_succ, Nat.mul_comm J q]
    omega
  have hr := represented_mass (B := B) (T := 16^J) (K := q)
    (powerWindows a b J) hT1 hBK hp hT hsize
  have hs : (∏ i, g i) ≤ ∏ i, ∑ h ∈ powerWindows a b J i, (h:ℝ)⁻¹ :=
    Finset.prod_le_prod₀ (fun i _ => (hg i).le) (fun i _ => hJ i)
  have hbound := (mul_le_mul_of_nonneg_left hs (show 0 ≤ (B:ℝ)/2 by positivity)).trans hr
  change c * (B:ℝ) ≤ _
  unfold c
  have hqL : 0 < ((q^L:ℕ):ℝ) := by positivity
  apply (le_of_mul_le_mul_left · hqL)
  convert hbound using 1
  field_simp <;> ring

#print axioms geometric_prime_box

theorem prime_subset_of_every_P {L q : ℕ} (a b : Fin L → ℕ)
    (ha : ∀ i, 1 ≤ a i) (hab : ∀ i, a i < b i) (hsumb : ∑ i, b i < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ P : ℕ in Filter.atTop, ∃ J : ℕ,
       0 < J ∧ 16^(q*J) ≤ P ∧ P < 16^q * 16^(q*J) ∧
       c * (P:ℝ) ≤ ((represented (16^(q*J)) (powerWindows a b J)).card : ℝ) := by
  obtain ⟨c,hc,hev⟩ := geometric_prime_box a b ha hab hsumb
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hev
  let base : ℕ := 16^q
  have hq : 0 < q := Nat.zero_lt_of_lt hsumb
  have hbase : 1 < base := by
    unfold base
    exact Nat.one_lt_pow (by omega) (by norm_num)
  have hbaseR : 0 < (base:ℝ) := by exact_mod_cast (show 0 < base by omega)
  refine ⟨c/(base:ℝ),div_pos hc hbaseR,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (base^(max 1 N))] with P hP
  have hP0 : 0 < P := (Nat.pow_pos (by omega)).trans_le hP
  let J := Nat.log base P
  have hJ : max 1 N ≤ J := (Nat.le_log_iff_pow_le hbase hP0.ne').mpr hP
  have hJ0 : 0 < J := (show 0 < max 1 N by omega).trans_le hJ
  have hbasePow : base^J = 16^(q*J) := by unfold base; rw [pow_mul]
  have hlow : 16^(q*J) ≤ P := hbasePow ▸ Nat.pow_log_le_self base hP0.ne'
  have hhigh : P < 16^q * 16^(q*J) := by
    have hx := Nat.lt_pow_succ_log_self hbase P
    change P < base^(J+1) at hx
    rw [pow_succ, hbasePow, mul_comm] at hx
    exact hx
  have hhighR : (P:ℝ) ≤ (base:ℝ) * ((16^(q*J):ℕ):ℝ) := by
    exact_mod_cast hhigh.le
  refine ⟨J,hJ0,hlow,hhigh,?_⟩
  have hp := hN J ((le_max_right _ _).trans hJ)
  refine (mul_le_mul_of_nonneg_left hhighR (div_pos hc hbaseR).le).trans ?_
  convert hp using 1
  field_simp

lemma prime_mem_window {L : ℕ} {a b : Fin L → ℕ} {J : ℕ}
    {i : Fin L} {p : ℕ} (hp : p ∈ powerWindows a b J i) :
    p.Prime ∧ 16^(a i*J) < p ∧ p ≤ 16^(b i*J) := by
  obtain ⟨hb,ha⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hb,pprime⟩ := Nat.mem_primesLE.mp hb
  exact ⟨pprime,lt_of_not_ge (fun h => ha (Nat.mem_primesLE.mpr ⟨h,pprime⟩)),hb⟩

lemma prime_windows_disjoint {L : ℕ} {a b : Fin L → ℕ} {J : ℕ}
    {i j : Fin L} (h : b i ≤ a j) :
    Disjoint (powerWindows a b J i) (powerWindows a b J j) := by
  refine Finset.disjoint_left.mpr fun p hpi hpj => ?_
  have hp₁ := (prime_mem_window hpi).2.2
  have hp₂ := (prime_mem_window hpj).2.1
  have hpow : (16:ℕ)^(b i*J) ≤ 16^(a j*J) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right J h)
  exact (not_lt_of_ge (hp₁.trans hpow)) hp₂

#print axioms prime_subset_of_every_P
#print axioms prime_windows_disjoint

end JSP269.PrimeBoxesDot

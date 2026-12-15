/-
Short flags, §6. Choose integer scales, with qJ the logarithmic
size of a long side and (q-s)J that of the sole unsieved side.
The critical interval uses s>0; if m<k we take s=0.
-/
import JSP269.ShortFlag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
noncomputable section
open Finset Filter
open scoped Classical
namespace JSP269.ShortFlag
variable {m r k : ℕ} {η : ℝ}

structure Scale (m r : ℕ) (η : ℝ) where
  L : ℕ
  a : ℕ
  b : ℕ
  q : ℕ
  s : ℕ
  ha : 1 ≤ a
  hq : s < q
  hb : a + (L+1) ≤ b
  hsum : (L+1) * b < q
  loss : (s:ℝ) ≤ (q:ℝ) * η
  gain : q*m + (1+b*r*m)*m + 1 ≤ a*(L+1)*r + q + s

/-- One large enough integer n works for all windows and all perturbations.
The proof uses the slack in k−m or, only if this is zero, in η. -/
theorem scales (hm : 2 ≤ m) (hk : m ≤ k)
    (hη : 0 ≤ η) (hcrit : m = k → 0 < η) : Nonempty (Scale m (k-1) η) := by
  let r := k - 1
  let R := m + (1+2*r*m)*m + 1
  let S := if m = k then R else 0
  obtain ⟨t,ht⟩ := exists_nat_gt ((R:ℝ)/η)
  let L := R + t
  let n := L + 1
  let a := n*(n+1)
  let b := a+n
  let q := (n+1)*a
  have hn : 1 ≤ n := by unfold n; omega
  have hR : R ≤ n := by unfold n L; omega
  have hna : n ≤ a := Nat.le_mul_of_pos_right n (Nat.succ_pos _)
  have ha : 1 ≤ a := hn.trans hna
  have hs : S ≤ n := by unfold S; split <;> omega
  have hloss : (S:ℝ) ≤ ((n:ℝ)+1)*η := by
    unfold S
    split
    · next he =>
        have hgt := (div_lt_iff₀ (hcrit he)).mp ht
        have ht' : (t:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show t ≤ n+1 by unfold n L; omega)
        exact hgt.le.trans (mul_le_mul_of_nonneg_right ht' hη)
    · simp only [Nat.cast_zero]
      positivity
  have hg : n*m+R ≤ n*r+n+S := by
    by_cases h : m = k
    · have hr : m = r+1 := by unfold r; omega
      rw [show S = R by simp [S,h], hr, mul_add,mul_one]
    · have hr : m ≤ r := by unfold r; omega
      have := Nat.mul_le_mul_left n hr
      omega
  refine ⟨⟨L,a,b,q,S*a,ha,?_,le_rfl,?_,?_,?_⟩⟩
  · exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hs) ha
  · change n*b < q
    unfold q b a
    nlinarith
  · unfold q
    push_cast
    exact (mul_le_mul_of_nonneg_right hloss (Nat.cast_nonneg a)).trans_eq (by ring)
  · have h1 : 1 + b*r*m ≤ a*(1+2*r*m) := by
      have h2 : b ≤ a*2 := by unfold b; omega
      have h3 := Nat.mul_le_mul_right m (Nat.mul_le_mul_right r h2)
      rw [mul_add,mul_one]
      calc
        _ ≤ a + (a * 2) * r * m := Nat.add_le_add ha h3
        _ = _ := by ring
    have h2 : a*m + (1+b*r*m)*m + 1 ≤ a*R := by
      calc
        _ ≤ a*m + (a*(1+2*r*m))*m + a :=
          Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right m h1) _) ha
        _ = _ := by unfold R; ring
    change q*m + (1+b*r*m)*m + 1 ≤ a*n*r + q + S*a
    calc
      _ = a*(n*m) + (a*m + (1+b*r*m)*m + 1) := by unfold q; ring
      _ ≤ a*(n*m) + a*R := Nat.add_le_add_left h2 _
      _ = a*(n*m+R) := by ring
      _ ≤ a*(n*r+n+S) := Nat.mul_le_mul_left a hg
      _ ≤ a*n*r + q + S*a := by unfold q; nlinarith

namespace Scale

variable (c : Scale m r η)

def lo (t : Fin (c.L+1)) := c.a + t.val
def hi (t : Fin (c.L+1)) := c.lo t + 1

theorem lo_lb (t) : c.a ≤ c.lo t := Nat.le_add_right _ _
theorem hi_ub (t) : c.hi t ≤ c.b :=
  le_trans (show c.hi t ≤ c.a+(c.L+1) by unfold hi lo; omega) c.hb
theorem sep (u v : Fin (c.L+1)) (h : u < v) : c.hi u ≤ c.lo v := by
  unfold hi lo; omega

theorem windows : ∑ t, c.hi t < c.q := by
  have hh := sum_le_card_nsmul univ c.hi c.b (fun t _ => c.hi_ub t)
  rw [card_univ,Fintype.card_fin,smul_eq_mul] at hh
  exact lt_of_le_of_lt hh c.hsum

def side (i₀ : Fin m) (J : ℕ) (i : Fin m) : ℕ :=
  if i = i₀ then 16^((c.q-c.s)*J) else 16^(c.q*J)

theorem side_pos (i₀ i : Fin m) (J : ℕ) : 0 < c.side i₀ J i := by
  unfold side
  split <;> positivity

theorem side_le (i₀ i : Fin m) (J : ℕ) : c.side i₀ J i ≤ 16^(c.q*J) := by
  unfold side
  split
  · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  · exact le_rfl

theorem side_long (i₀ : Fin m) (J : ℕ) (i : Fin m) (hi : i ≠ i₀) :
    c.side i₀ J i = 16^(c.q*J) := by simp [side,hi]

def base (J : ℕ) : ℝ := (16:ℝ)^J

theorem cast_pow (d J : ℕ) : ((16^(d*J) : ℕ):ℝ) = base J ^ d := by
  unfold base
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_comm,pow_mul]

theorem base_gt {J : ℕ} (hJ : 0 < J) : 1 < base J :=
  one_lt_pow₀ (by norm_num) hJ.ne'

theorem volume (i₀ : Fin m) (J : ℕ) :
    (∏ i, (c.side i₀ J i:ℝ)) * base J ^ c.s = base J ^ (c.q*m) := by
  have h (i : Fin m) :
      (c.side i₀ J i:ℝ) * (if i = i₀ then base J ^ c.s else 1) = base J^c.q := by
    by_cases hi : i = i₀
    · rw [side,ite_eq_left hi,ite_eq_left hi,cast_pow,← pow_add,Nat.sub_add_cancel c.hq.le]
    · rw [side,ite_eq_right hi,ite_eq_right hi,cast_pow,mul_one]
  have he := prod_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => h i)
  rw [prod_mul_distrib,prod_ite_eq',ite_eq_left (mem_univ _),
    prod_const,card_univ,Fintype.card_fin,← pow_mul] at he
  exact he

theorem det_growth (i₀ : Fin m) {J : ℕ} (hJ : 0 < J) (hfac : (m.factorial : ℝ) < base J)
    (i : Fin m) (hi : i ≠ i₀) :
    (m.factorial : ℝ) *
      (∏ u, (c.side i₀ J u:ℝ) * (base J * (((16^(c.b*J):ℕ):ℝ)^r)^m)) <
    (((16^(c.a*J):ℕ):ℝ)^(c.L+1))^r *
      ((c.side i₀ J i:ℝ) * (base J * (((16^(c.b*J):ℕ):ℝ)^r)^m)) := by
  have hz := base_gt hJ
  let e := 1+c.b*r*m
  have hE : base J * (((16^(c.b*J):ℕ):ℝ)^r)^m = base J ^ e := by
    unfold e
    rw [cast_pow,← pow_mul,← pow_mul,pow_add,pow_one,mul_assoc c.b]
  rw [hE,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul,
    c.side_long i₀ J i hi,cast_pow c.q,cast_pow c.a,← pow_mul,← pow_mul]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ base J ^ c.s by positivity)
  calc
    _ = (m.factorial : ℝ) * (((∏ u, (c.side i₀ J u:ℝ)) * base J ^ c.s) * base J ^ (e*m)) := by ring
    _ = (m.factorial : ℝ) * base J ^ (c.q*m + e*m) := by rw [c.volume,pow_add]
    _ < base J ^ (c.q*m + e*m + 1) := by
      rw [pow_succ,mul_comm (m.factorial : ℝ)]
      exact mul_lt_mul_of_pos_left hfac (by positivity)
    _ ≤ base J ^ (c.a*(c.L+1)*r + c.q + c.s + e) :=
      pow_le_pow_right₀ hz.le (le_trans c.gain (Nat.le_add_right _ _))
    _ = _ := by simp only [pow_add]; ring

theorem avoid_growth (i₀ : Fin m) {J : ℕ} (hJ : 0 < J)
    (i : Fin m) (hi : i ≠ i₀) :
    (c.side i₀ J i:ℝ)*((c.side i₀ J i:ℝ)*base J) <
      ((16^(c.a*J):ℕ):ℝ)^(3*c.q+1) := by
  rw [c.side_long i₀ J i hi,cast_pow,cast_pow,← pow_succ,← pow_add,← pow_mul]
  have h1 := Nat.le_mul_of_pos_left (3*c.q+1) c.ha
  have hq := c.hq
  exact pow_lt_pow_right₀ (base_gt hJ) (by omega)

theorem retained_volume (i₀ : Fin m) {J P : ℕ} (hJ : 0 < J) (hη : 0 ≤ η)
    (hlo : 16^(c.q*J) ≤ P) (hhi : P < 16^c.q * 16^(c.q*J)) :
    (P : ℝ)^((m:ℝ)-η) ≤ ((16:ℝ)^c.q)^m * (∏ i, (c.side i₀ J i:ℝ)) := by
  have hz := base_gt hJ
  have h1 : base J ^ c.q ≤ (P:ℝ) := (cast_pow c.q J) ▸ Nat.cast_le.mpr hlo
  have h2 : (P:ℝ) < (16:ℝ)^c.q * base J ^ c.q := by
    rw [← cast_pow]
    exact_mod_cast hhi
  have hP : 0 < (P:ℝ) := lt_of_lt_of_le (by positivity) h1
  have hh : base J ^ c.s ≤ (P:ℝ) ^ η := by
    rw [← Real.rpow_natCast]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hz.le c.loss) ?_
    rw [Real.rpow_natCast_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) h1 hη
  rw [Real.rpow_sub hP,Real.rpow_natCast]
  refine (div_le_iff₀ (by positivity)).mpr ?_
  calc
    _ ≤ ((16:ℝ)^c.q * base J^c.q)^m := pow_le_pow_left₀ hP.le h2.le _
    _ = ((16:ℝ)^c.q)^m * (∏ i, (c.side i₀ J i:ℝ)) * base J ^ c.s := by
      rw [mul_pow,← pow_mul,← pow_mul,mul_assoc,c.volume]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

theorem radius (c : Scale m r η) {J P : ℕ} (hJ : 0 < J)
    (hhi : P < 16^c.q * 16^(c.q*J)) :
    (P : ℝ)^(1/(2*(c.q:ℝ))) ≤ base J := by
  have hz := base_gt hJ
  have hq : 0 < (c.q:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt c.hq)
  have hlo : (16:ℝ) ≤ base J := by
    simpa [base] using pow_le_pow_right₀ (show (1:ℝ) ≤ 16 by norm_num) hJ
  have h2 : (P:ℝ) < (16:ℝ)^c.q * base J ^ c.q := by
    rw [← cast_pow]
    exact_mod_cast hhi
  have h3 : (P:ℝ) ≤ base J ^ (2*c.q) := by
    rw [two_mul,pow_add]
    exact h2.le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hlo _) (by positivity))
  refine le_trans (Real.rpow_le_rpow (by positivity) h3 (by positivity)) ?_
  rw [← Real.rpow_natCast_mul (by positivity), Nat.cast_mul,Nat.cast_ofNat,
      mul_one_div_cancel (by positivity),Real.rpow_one]
end Scale
end JSP269.ShortFlag


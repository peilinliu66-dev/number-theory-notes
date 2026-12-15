/-
Absolute rational height along a non-principal arithmetic scale. The
ultrafield here is the genuine quotient by eventual equality; small
height does not mean equality in this field.
-/
import JSP269.RadPrice
import OAI.NumberTheory.Vojta.Geometry.Ultrafield.Basic

noncomputable section
open Filter Real
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open scoped Classical
namespace JSP269.Scale

abbrev U (u : Ultrafilter ℕ) := Ultrafield u (fun _ => ℚ)
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

def Tiny (H : ℕ → ℝ) (x : U u) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, height (x.rep i) ≤ ε * H i

def Cheap (H : ℕ → ℝ) (x : U u) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, ∃ M : ℕ, 0 < M ∧ log M ≤ ε * H i ∧ covers M (x.rep i)

lemma tiny_mk {a : ℕ → ℚ} :
    Tiny H (Ultrafield.mk a : U u) ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, height (a i) ≤ ε * H i := by
  unfold Tiny
  exact forall_congr' fun _ => forall_congr' fun _ => eventually_congr
    ((Ultrafield.eventually_rep_mk u a).mono fun i h => by rw [h])

lemma cheap_mk {a : ℕ → ℚ} :
    Cheap H (Ultrafield.mk a : U u) ↔ ∀ ε : ℝ, 0 < ε →
       ∀ᶠ i in u, ∃ M : ℕ, 0 < M ∧ log M ≤ ε * H i ∧ covers M (a i) := by
  unfold Cheap
  exact forall_congr' fun _ => forall_congr' fun _ => eventually_congr
    ((Ultrafield.eventually_rep_mk u a).mono fun i h => by rw [h])

lemma Tiny.mul {x y : U u} (hx : Tiny H x) (hy : Tiny H y) : Tiny H (x*y) := by
  rw [← Ultrafield.mk_rep x, ← Ultrafield.mk_rep y, ← map_mul, tiny_mk]
  intro ε hε
  filter_upwards [hx (ε/2) (by positivity), hy (ε/2) (by positivity)] with i hi hj
  exact (height_mul_le ..).trans (by linarith)

lemma Tiny.div {x y : U u} (hx : Tiny H x) (hy : Tiny H y) : Tiny H (x/y) := by
  rw [← Ultrafield.mk_rep x, ← Ultrafield.mk_rep y, ← Ultrafield.mk_div, tiny_mk]
  intro ε hε
  filter_upwards [hx (ε/2) (by positivity), hy (ε/2) (by positivity)] with i hi hj
  exact (height_div_le ..).trans (by linarith)

lemma small_const (hH : Tendsto H u atTop) {c ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in u, c ≤ ε * H i := by
  filter_upwards [hH.eventually (eventually_ge_atTop (c / ε))] with i hi
  rwa [← div_le_iff₀' he]

lemma Tiny.sub (hH : Tendsto H u atTop) {x y : U u}
    (hx : Tiny H x) (hy : Tiny H y) : Tiny H (x-y) := by
  rw [← Ultrafield.mk_rep x, ← Ultrafield.mk_rep y, ← map_sub, tiny_mk]
  intro ε hε
  filter_upwards [hx (ε/3) (by positivity), hy (ε/3) (by positivity),
    small_const hH (c := Real.log 2) (show 0 < ε/3 by positivity)] with i hi hj hk
  change height (x.rep i - y.rep i) ≤ _
  rw [sub_eq_add_neg]
  apply (height_add_le ..).trans
  rw [height_neg]
  linarith

lemma tiny_one (hH : Tendsto H u atTop) : Tiny H (1 : U u) := by
  rw [← map_one Ultrafield.mk, tiny_mk]
  intro ε hε
  exact small_const hH (c := height (1 : ℚ)) hε

lemma Tiny.cheap {x : U u} (hx : Tiny H x) (hn : x ≠ 0) : Cheap H x := by
  have hn' : ∀ᶠ i in u, x.rep i ≠ 0 := Ultrafield.mk_ne_zero.mp (by simpa using hn)
  intro ε hε
  filter_upwards [hx (ε/2) (by positivity), hn'] with i hi hi'
  obtain ⟨M,hM,hb,hh⟩ := cover_small hi'
  exact ⟨M,hM,by linarith,hh⟩

lemma Cheap.joint {I : Type} [Fintype I] {z : I → U u} (h : ∀ i, Cheap H (z i))
    {ε : ℝ} (he : 0 < ε) (hH : Tendsto H u atTop) :
    ∀ᶠ i in u, ∃ M : ℕ, 0 < M ∧ log M ≤ ε * H i ∧ ∀ j, covers M ((z j).rep i) := by
  let d : ℝ := ε / (Fintype.card I + 1)
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [eventually_all.mpr (fun j => h j d hd),hH.eventually (eventually_ge_atTop 0)]
    with i hi hp
  choose M hM hm hc using hi
  refine ⟨∏ j, M j,Finset.prod_pos (fun j _ => hM j),?_,?_⟩
  · rw [Nat.cast_prod,Real.log_prod (fun j _ => by exact_mod_cast (hM j).ne')]
    refine (Finset.sum_le_sum (fun j _ => hm j)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hp
    have hh : ((Fintype.card I : ℝ) + 1) * d = ε := by unfold d; field_simp
    linarith
  · exact fun j => covers_of_dvd (hc j) (Finset.dvd_prod_of_mem M (Finset.mem_univ _))

end JSP269.Scale


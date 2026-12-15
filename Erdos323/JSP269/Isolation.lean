/-
Erdős #323: linear independence of power-sized units whose ratios have
large height. This algebraic part does not assume a uniformity theorem.
An isolated term can be preserved while killing one other term, using
a logarithmic derivative along a chosen absolute differential coordinate.
-/
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Finset OAI.NumberTheory.Vojta.Geometry
open scoped Classical

namespace JSP269.Scale
variable {K I J : Type} [Field K]

/-- A family of multiplicative test elements and a class of negligible
scalars. In the application the latter have height o(H); the former
include every nonzero negligible scalar and every input power. -/
structure Test (K I : Type) [Field K] where
  sm : K → Prop
  reg : K → Prop
  one : sm 1
  mul {x y} : sm x → sm y → sm (x*y)
  sub {x y} : sm x → sm y → sm (x-y)
  div {x y} : sm x → sm y → sm (x/y)
  regmul {x y} : reg x → sm y → y ≠ 0 → reg (x*y)
  L : I → K → K
  tiny {x} : reg x → ∀ i, sm (L i x)
  sep {x y} : x ≠ 0 → y ≠ 0 → (∀ i, L i x = L i y) → sm (x/y)
  deriv (i : I) (j : Type) (s : Finset j) (z : j → K) :
    ∑ l ∈ s, z l = 0 → ∑ l ∈ s, z l * L i (z l) = 0

namespace Test
variable (T : Test K I)

lemma neg {x} (hx : T.sm x) : T.sm (-x) := by
  simpa using T.sub (T.sub T.one T.one) hx

lemma regneg {x} (hx : T.reg x) : T.reg (-x) := by
  simpa using T.regmul hx (T.neg T.one) (neg_ne_zero.mpr one_ne_zero)

/-- Isolate any one term in a zero sum, without having to choose
representatives for a projective quotient. Zero entries are allowed. -/
theorem isolation (s : Finset J) (z : J → K)
    (hr : ∀ j ∈ s, z j ≠ 0 → T.reg (z j)) (hz : ∑ j ∈ s, z j = 0)
    (i : J) (hi : i ∈ s) (hni : z i ≠ 0) :
    ∃ j ∈ s, j ≠ i ∧ z j ≠ 0 ∧ T.sm (z i / z j) := by
  induction s using Finset.strongInductionOn generalizing z
  rename_i s ih
  ·
    by_contra! hiso
    obtain ⟨j,hj,hji,hnj⟩ : ∃ j ∈ s, j ≠ i ∧ z j ≠ 0 := by
      by_contra! hnone
      exact hni ((sum_eq_single_of_mem i hi hnone).symm.trans hz)
    obtain ⟨l,hl⟩ : ∃ l, T.L l (z i) ≠ T.L l (z j) := by
      by_contra! h
      exact hiso j hj hji hnj (T.sep hni hnj h)
    let c (a : J) := T.L l (z a) - T.L l (z j)
    let w (a : J) := z a * c a
    have hc (a) (ha : a ∈ s) (hna : z a ≠ 0) : T.sm (c a) :=
      T.sub (T.tiny (hr a ha hna) l) (T.tiny (hr j hj hnj) l)
    have hw : ∑ a ∈ s, w a = 0 := by
      unfold w c
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, T.deriv l J s z hz, hz, zero_mul, sub_zero]
    have hwr : ∀ a ∈ s.erase j, w a ≠ 0 → T.reg (w a) := by
      intro a ha hw'
      have hn := mul_ne_zero_iff.mp hw'
      have ha' := (mem_erase.mp ha).2
      exact T.regmul (hr a ha' hn.1) (hc a ha' hn.1) hn.2
    have hw' : ∑ a ∈ s.erase j, w a = 0 := by
      have e := sum_erase_add s w hj
      rw [hw,show w j = 0 by simp [w,c],add_zero] at e
      exact e
    have hic : c i ≠ 0 := sub_ne_zero.mpr hl
    obtain ⟨a,ha,hai,hna,hsa⟩ := ih (s.erase j) (erase_ssubset hj) w hwr hw'
      (mem_erase.mpr ⟨Ne.symm hji,hi⟩) (mul_ne_zero hni hic)
    have hn := mul_ne_zero_iff.mp hna
    have ha' := (mem_erase.mp ha).2
    have he : z i / z a = (w i / w a) * (c a / c i) := by
      unfold w
      field_simp [hn.1,hn.2]
    apply hiso a ha' hai hn.1
    rw [he]
    exact T.mul hsa (T.div (hc _ ha' hn.1) (hc _ hi hni))

lemma rev {x y : K} (h : T.sm (x/y)) : T.sm (y/x) := by
  simpa using T.div T.one h

lemma trans {x y z : K} (h : T.sm (x/y)) (g : T.sm (y/z)) (hy : y ≠ 0) :
    T.sm (x/z) := by
  simpa [div_mul_div_cancel₀ hy] using T.mul h g

theorem mate (s : Finset J) (z : J → K) (hr : ∀ j ∈ s, T.reg (z j))
    (hz : ∑ j ∈ s, z j = 0) (i : J) (hi : i ∈ s) (hni : z i ≠ 0)
    (hu : ∀ a ∈ s, a ≠ i → z a ≠ 0 → T.sm (z i / z a) →
      ∀ b ∈ s, b ≠ i → z b ≠ 0 → T.sm (z i / z b) → a = b) :
    ∃ j ∈ s, j ≠ i ∧ z i + z j = 0 := by
  obtain ⟨j,hj,hji,hnj,hrj⟩ := T.isolation s z (fun a ha _ => hr a ha) hz i hi hni
  refine ⟨j,hj,hji,?_⟩
  by_contra h
  let c := 1 - (-(z j / z i))
  have hc : T.sm c := T.sub T.one (T.neg (T.rev hrj))
  have he : z i * c = z i + z j := by unfold c; field_simp; ring
  have hcn : c ≠ 0 := (mul_ne_zero_iff.mp (by rwa [he] : z i*c ≠ 0)).2
  let w := fun a => if a = i then z i * c else z a
  have hi' : i ∈ s.erase j := mem_erase.mpr ⟨hji.symm,hi⟩
  have hr' : ∀ a ∈ s.erase j, w a ≠ 0 → T.reg (w a) := by
    intro a ha _
    unfold w
    split
    · exact T.regmul (hr _ hi) hc hcn
    · exact hr _ (mem_erase.mp ha).2
  have hw : ∑ a ∈ s.erase j, w a = 0 := by
    rw [← sum_erase_add _ _ hi',show w i = z i + z j by simp [w,he],←add_assoc]
    have heq : ∑ a ∈ (s.erase j).erase i, w a = ∑ a ∈ (s.erase j).erase i, z a :=
      sum_congr rfl fun a ha => ite_eq_right (mem_erase.mp ha).1
    rwa [heq,sum_erase_add _ _ hi',sum_erase_add _ _ hj]
  obtain ⟨a,ha,hai,hna,hsa⟩ := T.isolation _ w hr' hw i hi' (by simpa [w,he] using h)
  rw [show w i = z i * c by simp [w],show w a = z a from ite_eq_right hai] at hsa
  rw [show w a = z a from ite_eq_right hai] at hna
  have ha' : T.sm (z i / z a) := by
    rw [show z i / z a = (z i * c / z a) / c by field_simp]
    exact T.div hsa hc
  exact (mem_erase.mp ha).1 (hu a (mem_erase.mp ha).2 hai hna ha' j hj hji hnj hrj)

/-- A collision of two internally separated sums forces a common value
at every entry. -/
theorem match_value [Fintype J] (x y : J → K)
    (hr : ∀ i, T.reg (x i) ∧ T.reg (y i))
    (hn : ∀ i, x i ≠ 0 ∧ y i ≠ 0)
    (hs : ∀ i j, i ≠ j → ¬ T.sm (x i / x j) ∧ ¬ T.sm (y i / y j))
    (hz : ∑ i, x i = ∑ i, y i) (i : J) : ∃ j, x i = y j := by
  let z : Bool × J → K := fun p => if p.1 then x p.2 else -(y p.2)
  have hrz : ∀ j ∈ (univ : Finset (Bool × J)), T.reg (z j) := by
    rintro ⟨(_|_),j⟩ _
    · exact T.regneg (hr j).2
    · exact (hr j).1
  have hzz : ∑ j, z j = 0 := by
    rw [Fintype.sum_prod_type]
    simp [z,hz]
  have must (a : Bool × J) (ha : a ≠ (true,i)) (ht : T.sm (x i / z a)) :
      a.1 = false ∧ T.sm (x i / y a.2) := by
    rcases a with ⟨(_|_),j⟩
    · have hg := T.neg ht
      exact ⟨rfl,by simpa [z,div_neg] using hg⟩
    · have hi : i ≠ j := fun h => ha (by rw [h])
      exact ((hs i j hi).1 ht).elim
  obtain ⟨a,_,ha,he⟩ := T.mate _ z hrz hzz (true,i) (mem_univ _) (hn i).1
    (fun a _ ha _ hta b _ hb _ htb => by
      obtain ⟨h₁,h₂⟩ := must a ha hta
      obtain ⟨h₃,h₄⟩ := must b hb htb
      apply Prod.ext (h₁.trans h₃.symm)
      by_contra hn'
      exact (hs _ _ hn').2 (T.trans (T.rev h₂) h₄ (hn i).1))
  rcases a with ⟨(_|_),j⟩
  · exact ⟨j,by simpa [z,← sub_eq_add_neg,sub_eq_zero] using he⟩
  · have h : x i = -x j := eq_neg_of_add_eq_zero_left he
    have hq : T.sm (x i / x j) := by simpa [h,(hn j).1] using T.neg T.one
    exact ((hs i j (fun h₁ => ha (by rw [h₁]))).1 hq).elim

end Test
end JSP269.Scale


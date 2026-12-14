module

public import OPL.Liu757.TwoSaves

@[expose] public section

/-!
# Numerical core of the three-prescription argument
There are at most three original extra rows and at most two possible
duplications in a demand. Only an inclusion-minimal set of inconsistent
demands is installed; all of them survive. The hypotheses on exceptional
pieces are exactly the charges that remain to be verified geometrically.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


/-- At most one piece over a single surviving demand may cost more
than two, and then its local origin uses two defective blocks. -/
def SingleBudget (E Q N : Family α) (U : Finset α) (P : Collection α) (k d : ℕ) : Prop :=
  ∀ B ∈ foreign E U P, (B ∩ N).card = 1 → 2 < residual E Q U B →
    k ≤ 2 ∧ residual E Q U B + d ≤ 4 ∧
    ∀ C ∈ foreign E U P, C ≠ B → (C ∩ N).card = 1 → residual E Q U C ≤ 2

lemma Amend.budget (ha : Amend O E Q M U) (h : Challenge O E) (hr : Reduces M P)
    {d : ℕ} (hd : d ≤ 2) (hn : newRows E U P = N) (hs : SingleBudget E Q N U P k d) :
    ((∑ B ∈ foreign E U P, residual E Q U B) ≤ 2 * (N.card : ℤ)) ∨
      (k ≤ 2 ∧ (∑ B ∈ foreign E U P, residual E Q U B) + d ≤ 2 * (N.card : ℤ) + 2) := by
  let T := foreign E U P
  let w := fun B : Family α => 2 * ((B ∩ N).card : ℤ)
  have hw : ∑ B ∈ T, w B = 2 * (N.card : ℤ) := by
    unfold w T
    rw [←Finset.mul_sum,←Nat.cast_sum,hr.toPacking.sum_new hn]
  have hlim (B : Family α) (hb : B ∈ T) (hbad : w B < residual E Q U B) :
      (B ∩ N).card = 1 ∧ 2 < residual E Q U B := by
    have hh := ha.bound h ((sub_total (mem_foreign.mp hb).1).trans hr.sub)
      (hr.piece _ (mem_foreign.mp hb).1)
    have hc := Finset.card_pos.mpr (foreign_row hn hb)
    unfold w at hbad
    omega
  by_cases he : ∀ B ∈ T, residual E Q U B ≤ w B
  · exact .inl ((Finset.sum_le_sum he).trans_eq hw)
  push Not at he
  obtain ⟨B,hb,hb'⟩ := he
  obtain ⟨h₁,h₂⟩ := hlim B hb hb'
  obtain ⟨h₃,h₄,h₅⟩ := hs _ hb h₁ h₂
  have hg : ∀ C ∈ T.erase B, residual E Q U C ≤ w C := by
    intro C hc
    obtain ⟨hn',hc⟩ := Finset.mem_erase.mp hc
    by_contra! hbad
    obtain ⟨hcc,hh⟩ := hlim C hc hbad
    exact hh.not_ge (h₅ C hc hn' hcc)
  have hk := Finset.sum_le_sum hg
  refine .inr ⟨h₃,?_⟩
  have hm := Finset.sum_erase_add _ w hb
  have hl := Finset.sum_erase_add _ (residual E Q U) hb
  have hwB : w B = 2 := by simp [w,h₁]
  change (∑ B ∈ T, residual E Q U B) + d ≤ 2 * (N.card : ℤ) + 2
  omega

lemma Amend.away_price (ha : Amend O E Q (del E U ∪ N) U) (h : Challenge O E)
    (hr : Reduces (del E U ∪ N) P) (hs : del E U ⊂ E) (hn : Conflict (del E U) N) :
    (∑ B ∈ native E U P, residual E Q U B) ≤ ((missingRows E U P).card : ℤ) ∨
    ((∑ B ∈ native E U P, residual E Q U B) + 2 ≤
      ((off E U P).card : ℤ) + (missingRows E U P).card ∧
      ((foreign E U P).card ≤ 1 ∨ 4 ≤ (off E U P).card)) := by
  by_cases hh : (∑ B ∈ native E U P, residual E Q U B) ≤ ((missingRows E U P).card : ℤ)
  · exact .inl hh
  have he : (native E U P).Nonempty := by
    by_contra! he
    rw [he,Finset.sum_empty] at hh
    omega
  have hk := ha.home h hr hs he
  have hc := Finset.card_pos.mpr he
  refine .inr ⟨by omega,?_⟩
  by_contra! hz
  exact hh (ha.three_slots h hr hs hn (by omega) (by omega))

set_option maxHeartbeats 800000 in
lemma triple_numbers {ex sp nat : ℤ} {original actual d j off s : ℕ}
    (h₁ : 1 ≤ ex) (h₂ : actual ≤ original) (h₃ : original + d ≤ 3) (h₄ : d ≤ 2)
    (h₅ : off + 2 * actual + d ≤ 6 + original)
    (h₆ : ex + 12 + original + j ≤ sp + nat + 3 * actual + 3 * d)
    (h₇ : sp ≤ 4 * (s : ℤ))
    (h₈ : sp ≤ 2 * (actual : ℤ) ∨ original ≤ 2 ∧ sp + d ≤ 2 * (actual : ℤ) + 2)
    (h₉ : nat ≤ (j : ℤ) ∨ nat + 2 ≤ (off : ℤ) + j ∧ (s ≤ 1 ∨ 4 ≤ off)) :
    False := by omega

theorem Amend.triple_price (ha : Amend O E Q (del E (verts A) ∪ N) (verts A))
    (h : Challenge O E) (h₁ : 1 ≤ excess O E) (hf : Flock O E A) (hs : A.card = 3)
    (hn : Conflict (del E (verts A)) N) (hr : Reduces (del E (verts A) ∪ N) P)
    {d : ℕ} (hk : (Inc E (verts A)).card = 18 + k) (hc : N.card ≤ k)
    (hd : k + d ≤ 3) (hd' : d ≤ 2)
    (hw : (verts (del E (verts A) ∪ N)).card + (verts A).card ≤ (verts E).card)
    (hcost : toll Q N (verts A) ≤ (bonus O (Inc E (verts A)) : ℤ) + 3 * N.card + 3 * d)
    (hoff : (off E (verts A) P).card + 2 * N.card + d ≤ 6 + k)
    (hb : SingleBudget E Q N (verts A) P k d) : False := by
  have hne := hf.ne (Finset.card_pos.mp (by omega))
  have hnew := hn.new_eq ha.admiss.clean hr
  have hcharge := ha.flock hr hf h.admiss (k:=0) hw
  rw [←partition,hnew,hn.rise ha.admiss.clean] at hcharge
  have hp := ha.abroad h hr
  have hq := ha.budget h hr hd' hnew hb
  have hm := ha.away_price h hr (pin_delete hf.sub hne) hn
  exact triple_numbers h₁ hc hd hd' hoff (by omega) hp hq hm

end Liu757

module

public import OPL.Liu757.Ends

@[expose] public section

/-!
# Counting distinct contacted interiors in an equality reduction
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


variable {p q w : Port α} {I₁ I₂ I₃ I₄ : Finset α}

lemma outside_layout (hs : B ⊆ E) (A : Family α)
    (hz : 2 * A.card + idle O E B < (ports E B).card) :
    ∃ I ∈ layout O B, I ∉ A ∧ ∃ p ∈ ports E B, p.2 ∈ I := by
  by_contra! hn
  have hh : score B (layout O B) ≤ score E (layout O B) +
      ∑ I ∈ layout O B, if I ∈ A then 2 else 0 := by
    unfold score
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro I hi
    by_cases hk : I ∈ A
    · rw [ite_eq_left hk]
      exact (chosen_scored hi).1.max_credit.trans (Nat.le_add_left ..)
    rw [ite_eq_right hk]
    have hp : pos (E \ B) I = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hn I hi hk p (pos_mono (Finset.Subset.refl _)
        (chosen_scored hi).1.sub hp) (mem_pos.mp hp).2.1
    simpa only [hp,Finset.card_empty] using credit_lift hs I
  rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul] at hh
  have hl := Finset.card_le_card (show (layout O B).filter (· ∈ A) ⊆ A from
    fun _ h => (Finset.mem_filter.mp h).2)
  have hm := idle_account hs O
  unfold L at hm
  omega

lemma shared_intact (hs : B ⊆ E) (hz : idle O E B = 0) (hi : I ∈ layout O B)
    (hp : p ∈ ports E B) (hq : q ∈ ports E B) (hne : p ≠ q)
    (h1 : p.2 ∈ I) (h2 : q.2 ∈ I) : Intact O B I := by
  rcases (chosen_scored hi).cases with hi'|hi'
  · exact hi'
  have hk := idle_local hs hi
  rw [hz,hi'.2,Nat.add_zero] at hk
  exact False.elim (hne (Finset.card_le_one_iff.mp hk (mem_pos_of_port hp h1)
    (mem_pos_of_port hq h2)))

lemma no_third (hs : B ⊆ E) (hz : idle O E B = 0) (hi : I ∈ layout O B)
    (hp : p ∈ ports E B) (hq : q ∈ ports E B) (hw : w ∈ ports E B)
    (hpq : p ≠ q) (hpw : p ≠ w) (hqw : q ≠ w)
    (h1 : p.2 ∈ I) (h2 : q.2 ∈ I) (h3 : w.2 ∈ I) : False := by
  have hk := idle_local hs hi
  have hl : ({p,q,w} : Finset (Port α)) ⊆ pos (E \ B) I := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨mem_pos_of_port hp h1,mem_pos_of_port hq h2,mem_pos_of_port hw h3⟩
  have ha := Finset.card_le_card hl
  rw [Finset.card_eq_three.mpr ⟨p,q,w,hpq,hpw,hqw,rfl⟩] at ha
  have := (chosen_scored hi).1.max_credit
  omega

lemma TightRules.four (h : TightRules O B)
    (hi : I₁ ∈ layout O B) (hj : I₂ ∈ layout O B) (hk : I₃ ∈ layout O B)
    (hl : I₄ ∈ layout O B) (hij : I₁ ≠ I₂) (hik : I₁ ≠ I₃) (hjk : I₂ ≠ I₃)
    {u v : α} (hu : u ∈ I₁) (hv : v ∈ I₂) (hx : x ∈ I₃) (hy : y ∈ I₄) :
    Ask B {u,v,x,y} := by
  have hd := (chosen O B).1.disj
  have hi' := chosen_scored hi
  have hj' := chosen_scored hj
  have hk' := chosen_scored hk
  by_cases h₁ : I₁ = I₄
  · subst I₄
    apply (h.double _ _ _ hi' hj' hk' (hd hi hj hij) (hd hi hk hik)
      (hd hj hk hjk) _ hu _ hy _ hv _ hx).mono
    simp [Finset.insert_subset_iff]
  by_cases h₂ : I₂ = I₄
  · subst I₄
    apply (h.double _ _ _ hj' hi' hk' (hd hj hi hij.symm) (hd hj hk hjk)
      (hd hi hk hik) _ hv _ hy _ hu _ hx).mono
    simp [Finset.insert_subset_iff]
  by_cases h₃ : I₃ = I₄
  · subst I₄
    apply (h.double _ _ _ hk' hi' hj' (hd hk hi hik.symm) (hd hk hj hjk.symm)
      (hd hi hj hij) _ hx _ hy _ hu _ hv).mono
    simp [Finset.insert_subset_iff]
  exact h.single _ _ _ _ hi' hj' hk' (chosen_scored hl) (hd hi hj hij) (hd hi hk hik)
    (hd hi hl h₁) (hd hj hk hjk) (hd hj hl h₂) (hd hk hl h₃) _ hu _ hv _ hx _ hy

end Liu757

module

public import OPL.Liu757.MintPrice

@[expose] public section

/-!
# All scored frames pass through the pivot of the expansion
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


lemma row_inc_deg (h : e ∉ E) (i : α) :
    deg (insert e E) i = (if i ∈ e then 1 else 0) + deg E i := by
  have hv : e ∉ E.filter (i ∈ ·) := fun hi => h (Finset.mem_filter.mp hi).1
  rw [deg,Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem hv, Nat.add_comm]
    rfl
  exact (Nat.zero_add _).symm

variable {c : α}
namespace Mint
variable (h : Mint O E c u v x y z)
local notation "Δ" => (insert c (insert u (singleton v)) : Finset α)
local notation "Λ" => (insert x (insert c (singleton u)) : Finset α)
local notation "Ξ" => (insert y (insert c (singleton v)) : Finset α)
local notation "Θ" => (insert z (insert x (singleton y)) : Finset α)
local notation "Ω" => mint (E.erase Δ) c u v x y z
local notation "Γ" => mint O c u v x y z
include h

lemma tab : Pendant Ω Θ z := by
  refine ⟨by simp [mint],by simp,?_⟩
  intro e he hv
  simp only [mint,Finset.mem_insert] at he
  rcases he with he|rfl|rfl|he
  · exact he
  · simp [h.zy,h.zc,h.zv] at hv
  · simp [h.zx,h.zc,h.zu] at hv
  exact False.elim (h.noZ (Finset.mem_erase.mp he).2 hv)

lemma limited (h₀ : i ∈ Θ) : deg (insert Ξ (insert Λ (E.erase Δ))) i ≤ 1 := by
  rw [row_inc_deg h.in2,row_inc_deg h.in1]
  have hv : i ∉ verts E ∧ (i ∉ Ξ ∨ i ∉ Λ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at h₀
    rcases h₀ with hi|hi|hi <;> rw [hi]
    · exact ⟨h.dz,.inl (by simp [h.zy,h.zc,h.zv])⟩
    · exact ⟨h.dx,.inl (by simp [h.xy,h.xc,h.xv])⟩
    exact ⟨h.dy,.inr (by simp [h.xy.symm,h.yc,h.yu])⟩
  rw [gone_deg (show i ∉ verts (E.erase Δ) from fun hi => hv.1 (verts_mono (Finset.erase_subset ..) hi))]
  rcases hv.2 with hi|hi <;> rw [ite_eq_right hi] <;> split <;> omega

lemma avoid (ha : a.rows ⊆ Ω) : Θ ∉ a.rows := by
  intro ht
  obtain ⟨i,hi,hm⟩ := a.order_three ht h.tab.tip
    ((deg_subset ha z).trans_eq (pendant_iff.mp ⟨_,h.tab⟩))
  have hs := hm.trans (deg_subset ha i)
  unfold mint at hs
  rw [row_inc_deg h.in3,ite_eq_left hi] at hs
  have := h.limited hi
  omega

lemma untouched (ha : a.rows ⊆ Ω) : Disjoint Θ a.int := by
  have hs : a.rows ⊆ insert Ξ (insert Λ (E.erase Δ)) := by
    intro e he
    exact (Finset.mem_insert.mp (ha he)).resolve_left (fun hh => h.avoid ha (hh ▸ he))
  exact Finset.disjoint_left.mpr fun i hi hh =>
    (show ¬ 2 ≤ 1 by decide) ((a.high hh).trans ((deg_subset hs i).trans (h.limited hi)))

lemma survive (I : Finset α) : (pos E I).card ≤ (pos Ω I).card := by
  refine pos_change ?_
  intro i _
  have he := row_inc_deg (E:=E.erase Δ) (e:=Δ) (by simp) i
  rw [Finset.insert_erase h.old] at he
  unfold mint
  rw [he,row_inc_deg h.in3,row_inc_deg h.in2,row_inc_deg h.in1]
  by_cases hi : i ∈ Δ
  · have hp : i ∈ Λ ∨ i ∈ Ξ := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢
      tauto
    rw [ite_eq_left hi]
    rcases hp with hp|hp <;> rw [ite_eq_left hp] <;> split_ifs <;> omega
  rw [ite_eq_right hi]
  omega

lemma included (hz : L O E = 0) (hi : Scored Γ Ω I) : c ∈ I := by
  obtain ⟨a,ha,rfl⟩ := hi.1.frame
  have hd := h.untouched ha.sub
  by_contra hn
  have hx : x ∉ a.int := Finset.disjoint_left.mp hd (by simp)
  have hy : y ∉ a.int := Finset.disjoint_left.mp hd (by simp)
  have hl : Λ ∉ a.rows := fun hh => (show ¬ 2 ≤ 1 by decide) ((a.weight hh).trans
    (arm_at_most hx (fun hc => False.elim (hn hc))))
  have hr : Ξ ∉ a.rows := fun hh => (show ¬ 2 ≤ 1 by decide) ((a.weight hh).trans
    (arm_at_most hy (fun hc => False.elim (hn hc))))
  have hr' : a.On O E := by
    intro e he
    obtain ⟨he₁,he₂⟩ := Finset.mem_inter.mp (ha he)
    have he₀ : e ≠ Θ := fun hh => h.avoid ha.sub (hh ▸ he)
    have he₃ : e ≠ Ξ := fun hh => hr (hh ▸ he)
    have he₄ : e ≠ Λ := fun hh => hl (hh ▸ he)
    simp only [mint,Finset.mem_insert,he₀,he₃,he₄,false_or] at he₁ he₂
    exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp he₁).2,he₂⟩
  have hh := hr'.fits.le
  have hp := hi.2
  unfold credit at hh hp
  have := h.survive a.int
  omega

end Mint
end Liu757

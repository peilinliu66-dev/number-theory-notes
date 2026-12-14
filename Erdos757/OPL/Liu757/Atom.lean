module

public import OPL.Liu757.MintBound

@[expose] public section

/-!
# Atom lemma: the replacement consists of one frame and its tab
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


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

lemma top (hz : L O E = 0) (hp : pot O E = 2) (hg : Good Γ Ω) :
    ∃ a : Frame α, a.On Γ Ω ∧ Inc Ω a.int = a.rows ∧ del Ω a.int = {Θ} ∧
      verts (del Ω a.int) = verts Ω \ a.int := by
  have hm : excess Γ Ω ≤ 2 := hg.bound.resolve_right fun hh =>
    h.tab.fails (by rw [trio h.zx h.zy h.xy]; decide) hh.2.2
  have hP := h.profit.trans hp
  have hl : 2 ≤ L Γ Ω := by unfold excess at hm;omega
  have hh : (layout Γ Ω).Nonempty := by
    by_contra hn
    simp only [L,score,Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at hl
    omega
  obtain ⟨I,hI⟩ := hh
  have he : layout Γ Ω = {I} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hI,?_⟩
    intro J hJ
    by_contra hn
    exact Finset.disjoint_left.mp ((chosen Γ Ω).1.disj hJ hI hn)
      (h.included hz (chosen_scored hJ)) (h.included hz (chosen_scored hI))
  have hi := chosen_scored hI
  have hU : L Γ Ω ≤ 2 := by
    rw [L,score,he,Finset.sum_singleton]
    exact hi.1.max_credit
  have ht := hg.tight (by unfold excess;omega) (by omega)
  obtain ⟨a,ha,rfl⟩ := hi.1.frame
  have hR := ht.removal _ hi
  refine ⟨a,ha,ha.intact (ht.intact _ hi).2,?_,hR.2.1⟩
  have hh : Θ ∈ del Ω a.int := mem_del.mpr ⟨h.tab.edge,h.untouched ha.sub⟩
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hh,?_⟩
  intro e he
  by_contra hn
  have hos : ∀ f ∈ del Ω a.int, f ≠ Θ → f ∈ E := by
    intro f hf hn
    obtain ⟨hw,hn'⟩ := mem_del.mp hf
    simp only [mint,Finset.mem_insert] at hw
    rcases hw with he'|rfl|rfl|hw
    · contradiction
    · exact False.elim (Finset.disjoint_left.mp hn' (by simp : c ∈ Ξ) (h.included hz hi))
    · exact False.elim (Finset.disjoint_left.mp hn' (by simp : c ∈ Λ) (h.included hz hi))
    exact (Finset.mem_erase.mp hw).2
  have hx := hR.1.joined _ (Finset.singleton_subset_iff.mpr hh)
    (Finset.singleton_nonempty Θ) ⟨e,Finset.mem_sdiff.mpr ⟨he,by simpa⟩⟩
  obtain ⟨i,hu,hv⟩ := Finset.not_disjoint_iff.mp hx
  obtain ⟨f,hf,hw⟩ := mem_verts.mp hv
  obtain ⟨hf,hn⟩ := Finset.mem_sdiff.mp hf
  have ht := subset_verts (hos _ hf (by simpa using hn)) hw
  rw [show verts {Θ} = Θ by simp [verts]] at hu
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with hu|hu|hu <;> subst i
  · exact h.dz ht
  · exact h.dx ht
  exact h.dy ht

lemma atom (hz : L O E = 0) (hp : pot O E = 2) (hg : Good Γ Ω) :
    (verts E).card = 7 ∧ E.card = 5 ∧ E.erase Δ ⊆ O ∧ τ E = 3 := by
  obtain ⟨a,ha,ha',hr,hv⟩ := h.top hz hp hg
  have hs := ha.inside
  have hc := Finset.card_sdiff_add_card_eq_card hs
  rw [←hv,hr,a.seven] at hc
  have hu : (verts {Θ}).card = 3 := by
    rw [show verts {Θ} = Θ by simp [verts]]
    exact trio h.zx h.zy h.xy
  have he := inc_card_add_del Ω a.int
  rw [ha',a.six,hr,Finset.card_singleton] at he
  obtain ⟨h1,h2⟩ := h.size
  have hold : E.erase Δ ⊆ O := by
    intro f hf
    have ht : f ∈ Ω := by
      simp only [mint,Finset.mem_insert]
      exact Or.inr (Or.inr (Or.inr hf))
    have hb : f ∉ del Ω a.int := by
      rw [hr]; exact fun hh => h.last ((Finset.mem_singleton.mp hh) ▸ (Finset.mem_erase.mp hf).2)
    have hq : f ∈ a.rows := by
      rw [←ha',←inc_del];exact Finset.mem_sdiff.mpr ⟨ht,hb⟩
    have ho := (Finset.mem_inter.mp (ha hq)).2
    have hf := (Finset.mem_erase.mp hf).2
    simp only [mint,Finset.mem_insert] at ho
    rcases ho with rfl|rfl|rfl|ho
    · exact False.elim (h.last hf)
    · exact False.elim (h.second hf)
    · exact False.elim (h.first hf)
    exact ho
  refine ⟨by omega,by omega,hold,?_⟩
  have hb := h.adm.bill_ordinary (Finset.subset_inter (Finset.erase_subset Δ E) hold)
  have hd := Finset.add_sum_erase E (fee O) h.old
  rw [fee_mark (trio h.cu h.cv h.uv) h.red] at hd
  have := Finset.card_erase_add_one h.old
  unfold pot potOn bill at hp
  unfold bill at hb
  omega

end Mint
end Liu757

module

public import OPL.Liu757.NipOne

@[expose] public section

/-!
# When two old rows disappear each contains a bridge for every surviving arm
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace Fleet
variable (p : Fleet α)
open Dock
attribute [local irreducible] f7


variable {C : Family α} {n : Fin 7}


namespace Nip
variable {p : Fleet α} {w : α} (h : p.Nip x y w)
local notation "B₁" => p.inset x y w
local notation "M₁" => p.across B₁
include h


lemma deepFreeze (hr : Reduces M₁ P) : ¬p.hot P w ∧ ∀ i ∈ p.tips, ¬p.hot P i := by
  have H (n : Fin 7) (hn : n = 5 ∨ n = 6) (j : α) (hj : j ∈ p.stern n) (hj' : j ∈ ({x,y} : Finset α)) :
      ¬p.hot P w ∧ ∀ i ∈ p.stern n, ¬p.hot P i := by
    have h1 := h.sharp hn hr
    have := p.far_one hr.toPacking {x,y}
    have := h.twoLost hr
    obtain ⟨hw,k,hk,hk',hck⟩ := h.frost hn hr (by omega)
    have heq : ({j,k} : Finset α) = p.stern n :=
      Finset.eq_of_subset_of_card_le (Finset.insert_subset hj (Finset.singleton_subset_iff.mpr hk))
        (by rw [p.rear2,Finset.card_pair (show j ≠ k from fun hh => hk' (hh ▸ hj'))])
    rw [←heq]
    refine ⟨hw,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact h.chilled hr hj'
    exact (Finset.mem_singleton.mp hi).symm ▸ hck
  have ha := H 5 (.inl rfl) y (by simpa [stern] using h.yz) (by simp)
  have hb := H 6 (.inr rfl) x (by simpa [stern] using h.xw) (by simp)
  refine ⟨ha.1,?_⟩
  intro i hi
  rcases Finset.mem_union.mp hi with h1|h2
  · exact hb.2 i (by simpa [stern] using h1)
  exact ha.2 i (by simpa [stern] using h2)

lemma twoBridges (hr : Reduces M₁ P) (hf : Runway p.d.board U V F)
    (hu : U ⊆ p.tips) (hv : ∀ i ∈ V, p.hot P i) :
    ∀ g ∈ p.gone M₁ P, g ∈ p.d.board ∧ Tether U V g := by
  have H (g : Finset α) (hg : g ∈ F) (ht : Tether U V g) : g ∈ p.gone M₁ P := by
    by_contra hh
    have hne : g ≠ {x,y,w} := by
      rintro rfl
      obtain ⟨i,hi,hi'⟩ := Finset.not_disjoint_iff.mp ht.2
      have hc := h.deepFreeze hr
      have ham := hv _ hi'
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · exact hc.2 _ h.xt ham
      · exact hc.2 _ h.yt ham
      exact hc.1 ham
    obtain ⟨i,hi,hh⟩ := p.crossOver hr.toPacking (savedSand (hf.forward.sub hg) hne hh) ht hv
    exact (h.deepFreeze hr).2 i (hu hi) hh
  obtain ⟨e,he,f,hf',hne,hte,htf⟩ := hf.bridges
  have hu' : ({e,f} : Family α) = p.gone M₁ P := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset (H _ he hte) (Finset.singleton_subset_iff.mpr (H _ hf' htf)))
    (by rw [Finset.card_pair hne,h.twoLost hr])
  intro g hg
  rw [←hu',Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl|rfl
  · exact ⟨hf.forward.sub he,hte⟩
  exact ⟨hf.forward.sub hf',htf⟩
end Nip

end Fleet
end Liu757


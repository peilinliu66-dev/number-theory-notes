module

public import OPL.Liu757.PetalEdges

@[expose] public section

/-!
# Each old row at a tip is uniquely charged to one of three different excluded additions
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


lemma lastThree (hk : p.d.Leg n U) (hi : i ∈ U) : deg p.d.board i ≤ 3 := by
  have he := (Finset.mem_inter.mp (hk.incident p.hw)).1
  have hx : i ∈ insert (p.d.ρ n) U := Finset.mem_insert_of_mem hi
  have h4 := p.d.src.degree (subset_verts he hx)
  have hss : p.d.board ⊆ p.d.E := Finset.inter_subset_left.trans p.d.cut.1
  have hs := deg_split hss i
  have hq : insert (p.d.ρ n) U ∉ p.d.board := fun hh => Finset.disjoint_left.mp
    (mem_del.mp (Finset.mem_inter.mp hh).1).2 (Finset.mem_insert_self ..) (p.d.loc n)
  have hc := deg_pos (subset_verts (Finset.mem_sdiff.mpr ⟨he,hq⟩) hx)
  omega

lemma usedThrice (hi : i ∈ p.tips) : deg p.d.board i ≤ 3 := by
  rcases Finset.mem_union.mp hi with h|h
  · exact p.lastThree p.legs.a2 h
  exact p.lastThree p.legs.a5 h

def Bloom (C : α → Family α) : Prop := ∀ j ∈ p.tips, p.Petal (p.tips.erase j) (C j)

namespace Bloom
variable {p : Fleet α} {σ : α → Family α} (h : p.Bloom σ)
include h

lemma different (hi : i ∈ p.tips) (hj : l ∈ p.tips) (hne : i ≠ l) :
    Disjoint (σ i) (σ l) ∧ Disjoint (verts (σ i) \ p.tips) (verts (σ l) \ p.tips) := by
  have hm : i ∈ p.tips.erase l := Finset.mem_erase.mpr ⟨hne,hi⟩
  exact (h _ hi).disj (h _ hj) (fun he => Finset.notMem_erase i p.tips (he.symm ▸ hm))

lemma order (hi : i ∈ p.tips) : ∃ φ : α → Finset α,
    (∀ j ∈ p.tips.erase i, φ j ∈ σ j) ∧
    (p.tips.erase i).image φ = p.d.board.filter (i ∈ ·) := by
  have hh : ∀ j : α, ∃ g : Finset α, j ∈ p.tips.erase i → g ∈ σ j ∧ i ∈ g := by
    intro j
    by_cases hj : j ∈ p.tips.erase i
    · have h1 := Finset.mem_erase.mp hj
      obtain ⟨g,hg⟩ := mem_verts.mp ((h _ h1.2).used (Finset.mem_erase.mpr ⟨Ne.symm h1.1,hi⟩))
      exact ⟨g,fun _ => hg⟩
    exact ⟨∅,fun he => (hj he).elim⟩
  choose φ hφ using hh
  refine ⟨φ,fun _ hj => (hφ _ hj).1,?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hg
    exact Finset.mem_filter.mpr ⟨(h _ (Finset.mem_of_mem_erase hj)).orig (hφ _ hj).1,(hφ _ hj).2⟩
  have hin : Set.InjOn φ (p.tips.erase i : Set α) := by
    intro j hj k hk he
    by_contra hn
    exact Finset.disjoint_left.mp (h.different (Finset.mem_of_mem_erase hj)
      (Finset.mem_of_mem_erase hk) hn).1 (hφ _ hj).1 (he.symm ▸ (hφ _ hk).1)
  rw [Finset.card_image_of_injOn hin,Finset.card_erase_of_mem hi,p.top3]
  exact p.usedThrice hi

lemma use (he : e ∈ p.d.board) (hi : i ∈ p.tips) (hx : i ∈ e) :
    ∃ j ∈ p.tips, e ∈ σ j := by
  obtain ⟨φ,hh,heq⟩ := h.order hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (heq.symm ▸ Finset.mem_filter.mpr ⟨he,hx⟩ :
    e ∈ (p.tips.erase i).image φ)
  exact ⟨j,Finset.mem_of_mem_erase hj,hh _ hj⟩

lemma one (hj : l ∈ p.tips) (hi : i ∈ p.tips.erase l) : deg (σ l) i = 1 := by
  obtain ⟨φ,hh,heq⟩ := h.order (Finset.mem_of_mem_erase hi)
  apply Finset.card_eq_one.mpr
  refine ⟨φ l,?_⟩
  ext g
  constructor
  · intro hg
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hg
    obtain ⟨j,hm,rfl⟩ := Finset.mem_image.mp (heq.symm ▸ Finset.mem_filter.mpr ⟨(h l hj).orig ha,hb⟩ :
      g ∈ (p.tips.erase i).image φ)
    have hq : j = l := by
      by_contra hn
      exact Finset.disjoint_left.mp (h.different (Finset.mem_of_mem_erase hm) hj hn).1 (hh _ hm) ha
    exact Finset.mem_singleton.mpr (congrArg φ hq)
  intro hg
  obtain rfl := Finset.mem_singleton.mp hg
  have h₀ : l ∈ p.tips.erase i := Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_erase.mp hi).1,hj⟩
  have hz := Finset.mem_image_of_mem φ h₀
  rw [heq] at hz
  exact Finset.mem_filter.mpr ⟨hh _ h₀,(Finset.mem_filter.mp hz).2⟩

end Bloom

end Fleet
end Liu757


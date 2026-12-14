module

public import OPL.Liu757.BloomFasten

@[expose] public section

/-!
# Contradiction to four failed triple choices and existence of one safe ordinary third row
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


namespace Bloom
variable {p : Fleet α} {σ : α → Family α} (h : p.Bloom σ)
include h


theorem impossible : False := by
  obtain ⟨F,hF,hall,e,he,hx,hclose⟩ := p.ring.w2.web p.pick.j2
  have ha : p.W ⊆ p.tips := Finset.subset_union_left
  have H {i : α} (hi : i ∈ verts F) (hn : i ∉ p.W) : i ∉ p.tips := by
    rcases hall i hi with ht|⟨g,hg,hi,hg'⟩
    · exact Finset.disjoint_right.mp p.separated (Finset.mem_union_left _ (Finset.mem_union_right _ ht))
    intro hh
    obtain ⟨j,hj,hj'⟩ := Finset.not_disjoint_iff.mp hg'
    exact hn ((p.thin (hF hg) hj hi (ha hj') hh) ▸ hj')
  obtain ⟨i,hi,hi'⟩ := Finset.not_disjoint_iff.mp hx
  obtain ⟨l,hl,hm⟩ := h.use (hF he) (ha hi') hi
  have hh := hclose _ (Finset.mem_powerset.mpr (show F ∩ σ l ⊆ F from Finset.inter_subset_left))
    (Finset.mem_inter.mpr ⟨he,hm⟩)
  have hd : verts (F ∩ σ l) ⊆ verts (σ l) := verts_mono Finset.inter_subset_right
  rcases hh with hv|⟨g,hg,hn,j,hj,hj',hn',hb⟩
  · exact h.apart hl (hv.trans hd)
  apply hn
  refine Finset.mem_inter.mpr ⟨hg,h.fasten hl (hd hj') (H (subset_verts hg hj) hn') (hF hg) hj ?_⟩
  rcases hb with hme|⟨k,hk,hk',hnk,hne⟩
  · exact .inl (fun he => hme (he.mono_right ha))
  exact .inr ⟨k,hk,hd hk',H (subset_verts hg hk) hnk,hne⟩
end Bloom

lemma newTriple : ∃ f, p.Berth f ∧ InQ (insert f p.d.board) := by
  by_contra! hn
  have hh : ∀ i : α, ∃ D : Family α, i ∈ p.tips → p.Petal (p.tips.erase i) D := by
    intro i
    by_cases hi : i ∈ p.tips
    · have hb : p.Berth (p.tips.erase i) := ⟨Finset.erase_subset ..,
        by rw [Finset.card_erase_of_mem hi,p.top3]⟩
      obtain ⟨D,hd⟩ := p.coveredBy hb (hn _ hb)
      exact ⟨D,fun _ => hd⟩
    exact ⟨∅,fun h => (hi h).elim⟩
  choose σ hσ using hh
  exact Bloom.impossible (p:=p) (σ:=σ) hσ

end Fleet
end Liu757


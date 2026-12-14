module

public import OPL.Liu757.NipTwo

@[expose] public section

/-!
# The same missing triple would need four distinct terminals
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


lemma allKept (hr : Reduces M₁ P) : ∀ e ∈ p.jaws, e ∉ p.gone M₁ P := by
  obtain ⟨D,hD⟩ := p.ring.w1.rev.runway (by rw [Finset.union_comm]; exact p.pick.j1)
  obtain ⟨F,hF⟩ := p.ring.w2.runway p.pick.j2
  obtain ⟨J,hJ⟩ := p.ring.w4.rev.runway (by rw [Finset.union_comm]; exact p.pick.j4)
  obtain ⟨K,hK⟩ := p.ring.w5.runway p.pick.j5
  have hne : ¬p.jaws ⊆ p.gone M₁ P := fun hh => by
    have := Finset.card_le_card hh;rw [p.jaw4,h.twoLost hr] at this;omega
  obtain ⟨f,hf,hn⟩ := Finset.not_subset.mp hne
  intro g hg hj
  apply Finset.disjoint_left.mp p.separated' hg
  have H {A : Family α} {L Q₁ : Finset α} (hw : Runway p.d.board L Q₁ A)
      (hl : L ⊆ p.tips) (hv : Q₁ ⊆ f) : g ∈ p.d.sand :=
    (Finset.mem_inter.mp (h.twoBridges hr hw hl (paint hf hn hv) _ hj).1).1
  have hs : f = p.left ∨ f = p.right ∨ f = p.port ∨ f = p.star := by simpa [jaws] using hf
  rcases hs with rfl|rfl|rfl|rfl
  · exact H hK Finset.subset_union_right (Finset.subset_insert ..)
  · exact H hD Finset.subset_union_left (Finset.subset_insert ..)
  · exact H hF Finset.subset_union_left (Finset.subset_insert ..)
  exact H hJ Finset.subset_union_right (Finset.subset_insert ..)

theorem impossible : False := by
  obtain ⟨P,hr⟩ := h.gain.cleanM.reduce
  obtain ⟨g,hg⟩ := Finset.card_pos.mp (show 0 < (p.gone M₁ P).card from h.noZero hr)
  obtain ⟨D,hD⟩ := p.ring.w1.rev.runway (by rw [Finset.union_comm]; exact p.pick.j1)
  obtain ⟨K,hK⟩ := p.ring.w5.runway p.pick.j5
  obtain ⟨hb,hv⟩ := h.twoBridges hr hD Finset.subset_union_left
    (paint (p.marked (.inr rfl)) (h.allKept hr _ (p.marked (.inr rfl))) (Finset.subset_insert ..)) _ hg
  obtain ⟨_,hu⟩ := h.twoBridges hr hK Finset.subset_union_right
    (paint (p.marked (.inl rfl)) (h.allKept hr _ (p.marked (.inl rfl))) (Finset.subset_insert ..)) _ hg
  obtain ⟨a,ha,ha'⟩ := Finset.not_disjoint_iff.mp hu.2
  obtain ⟨b,hb1,hb'⟩ := Finset.not_disjoint_iff.mp hv.2
  obtain ⟨c,hc,hc'⟩ := Finset.not_disjoint_iff.mp hv.1
  obtain ⟨d,hd,hd'⟩ := Finset.not_disjoint_iff.mp hu.1
  have h1 : a ≠ b := fun h => Finset.disjoint_left.mp p.ring.d0 ha' (h.symm ▸ hb')
  have h2 : c ≠ d := fun h => Finset.disjoint_left.mp p.free hc' (h.symm ▸ hd')
  have hf : ({a,b}:Finset α) ⊆ p.contacts := Finset.insert_subset
    (by simp [contacts,ha']) (Finset.singleton_subset_iff.mpr (by simp [contacts,hb']))
  have ht : ({c,d}:Finset α) ⊆ p.tips := Finset.insert_subset (Finset.mem_union_left _ hc')
    (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hd'))
  have hs : ({a,b} ∪ {c,d} : Finset α) ⊆ g := Finset.union_subset
    (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb1))
    (Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hd))
  have hm := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint (p.separated.symm.mono hf ht),Finset.card_pair h1,
    Finset.card_pair h2,p.ring.ok.l3.card3 _ hb] at hm
  omega

end Nip

end Fleet
end Liu757


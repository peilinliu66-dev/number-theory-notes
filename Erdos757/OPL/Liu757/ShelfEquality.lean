module

public import OPL.Liu757.Destiny

@[expose] public section

/-!
# The equality for G and the exclusion of every terminal in every minimum transversal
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



lemma account : τ p.mid + 3 = τ p.d.E := by
  obtain ⟨P,hp⟩ := p.midClean.reduce
  obtain ⟨e,he,hsel⟩ := p.selectArm P
  obtain ⟨hm,hv⟩ := p.midMarch hp he hsel
  have hs : p.block ⊆ p.mid := by rw [p.unroll];exact Finset.subset_union_left
  have h := hm.combined hs (.inl rfl) hv
  have hu := Voyage.slots hv hp.toPacking
  change p.allowance 5 P ≤ _ at hu
  rw [Finset.card_singleton,Nat.add_sub_cancel] at hu
  change p.allowance 5 P ≤ (p.gone p.mid P).card at hu
  have hh := upperBound (p.stern 5) (verts (total P))
  rw [p.rear2] at hh
  have ht := p.groundFloor he
  have hf : p.far P ∅ = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    exact fun _ hd had => p.emptyOut (hp.sub (sub_total hd had.1))
  rw [hf,Finset.card_empty] at h
  obtain ⟨T,hT⟩ := p.midClean.opt
  have := p.raise hT.1
  rw [hT.2] at this
  omega

lemma closedGate (ht : IsTransversal p.mid T) (hj : ¬Disjoint p.tips T) :
    τ p.mid < T.card := by
  obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp hj
  have := p.bonus ht hy hx
  have := p.account
  omega

lemma emptyRoad (hf : f ⊆ p.tips) : f ∉ p.mid := by
  intro he
  obtain ⟨T,hT⟩ := p.midClean.opt
  obtain ⟨i,hi⟩ := hT.1 f he
  have := p.closedGate hT.1 (Finset.not_disjoint_iff.mpr
    ⟨i,hf (Finset.mem_inter.mp hi).1,(Finset.mem_inter.mp hi).2⟩)
  have := hT.2
  omega

lemma tips_in : p.tips ⊆ verts p.mid := by
  intro i hi
  by_contra hn
  have hx : i ∉ verts p.d.core := Finset.disjoint_left.mp p.dry hi
  have h1 := (p.outside (Finset.mem_union_left _ hi)).2
  rw [←p.d.dry hx] at h1
  have h2 := h1.trans (p.smooth.preserve (fun h => hx (h.symm ▸ p.d.loc 4)))
  have hh : (p.d.kit.filter (i ∈ ·)).card ≤ 2 := by
    refine le_trans (Finset.card_le_card (show p.d.kit.filter (i ∈ ·) ⊆ {p.heel,p.toe} from ?_))
      ((Finset.card_insert_le ..).trans (by simp))
    intro g hg
    obtain ⟨hg,hi⟩ := Finset.mem_filter.mp hg
    exact (Finset.mem_union.mp (p.deposit hg)).resolve_left (fun hm => hn
      (subset_verts (show g ∈ p.mid from Finset.mem_insert_of_mem hm) hi))
  change deg p.d.kit i ≤ 2 at hh
  omega

lemma tips_sand : p.tips ⊆ verts p.d.sand := by
  intro i hi
  have hh := p.tips_in hi
  rw [p.unroll] at hh
  obtain ⟨e,he,hx⟩ := mem_verts.mp hh
  exact subset_verts ((Finset.mem_union.mp he).resolve_left
    (fun hm => Finset.disjoint_left.mp (p.fore_disjoint hm) hi hx)) hx

end Fleet
end Liu757


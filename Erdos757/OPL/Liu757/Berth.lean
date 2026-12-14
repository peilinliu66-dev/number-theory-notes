module

public import OPL.Liu757.ThinTips

@[expose] public section

/-!
# One ordinary triple on the four tips: linearity and rank through both markings
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


lemma addRow_rank (ha : 2 < railRank B U) (hb : 4 ≤ railRank B (U ∪ e)) :
    2 < railRank (insert e B) U := by
  obtain ⟨D,hd⟩ := rail_exists (insert e B) U
  rw [hd.value]
  by_cases he : e ∈ D
  · have hs : D.erase e ⊆ B := fun g hg => (Finset.mem_insert.mp
      (hd.sub (Finset.mem_of_mem_erase hg))).resolve_left (Finset.mem_erase.mp hg).1
    have hh := hb.trans (rail_le hs _)
    have hx : U ∪ e ∪ verts (D.erase e) = U ∪ verts D := by
      have h : e ∪ verts (D.erase e) = verts D := by
        simpa only [verts,Finset.biUnion_insert,id_eq] using congrArg (verts (α:=α)) (Finset.insert_erase he)
      rw [Finset.union_assoc,h]
    unfold rankBill at *
    rw [hx,Finset.card_erase_of_mem he] at hh
    omega
  exact ha.trans_le (rail_le (B:=B)
    (show D ⊆ B from fun _ hg => (Finset.mem_insert.mp
      (hd.sub hg)).resolve_left (fun h => he (h ▸ hg))) _)

lemma addRow_gap (hq : InQ B) (hr : 3 ≤ railRank B e)
    (hd : D ⊆ insert e B) (hn : D.Nonempty) : D.card + 2 ≤ (verts D).card := by
  by_cases he : e ∈ D
  · have hs : D.erase e ⊆ B := fun g hg => (Finset.mem_insert.mp
      (hd (Finset.mem_of_mem_erase hg))).resolve_left (Finset.mem_erase.mp hg).1
    have hh := hr.trans (rail_le hs _)
    have hx : e ∪ verts (D.erase e) = verts D := by
      simpa only [verts,Finset.biUnion_insert,id_eq] using congrArg (verts (α:=α)) (Finset.insert_erase he)
    rw [rankBill,hx,Finset.card_erase_of_mem he] at hh
    omega
  exact hq.gap D (fun _ hg => (Finset.mem_insert.mp (hd hg)).resolve_left (fun h => he (h ▸ hg))) hn

namespace Fleet
variable (p : Fleet α)
open Dock
attribute [local irreducible] f7


variable {C : Family α} {n : Fin 7}


structure Berth (f : Finset α) : Prop where
  sub : f ⊆ p.tips
  size : f.card = 3

namespace Berth
variable {p : Fleet α} (h : p.Berth f)
include h

lemma clear : f ∉ p.d.sand :=
  fun hh => p.emptyRoad h.sub (Finset.mem_insert_of_mem (Finset.mem_union_right _ hh))

lemma off : Disjoint f (verts p.d.core) := p.dry.mono_left h.sub

lemma width : 3 ≤ railRank p.d.board f := by
  have hg := p.pick.h4
  have hm : (p.tips \ f).card = 1 := by rw [Finset.card_sdiff_of_subset h.sub,p.top3,h.size]
  obtain ⟨D,hd⟩ := rail_exists p.d.board f
  have hs : p.tips ∪ verts D ⊆ (f ∪ verts D) ∪ (p.tips \ f) := by
    intro i hi
    simp only [Finset.mem_union,Finset.mem_sdiff] at *
    tauto
  have := (Finset.card_le_card hs).trans (Finset.card_union_le ..)
  have hx := (show 4 ≤ railRank p.d.board p.tips from hg).trans (rail_le hd.sub _)
  rw [hd.value]
  unfold rankBill at *
  omega

lemma limit {g : Finset α} (hg : g ∈ p.block ∪ p.d.board) : (g ∩ f).card ≤ 1 := by
  rcases Finset.mem_union.mp hg with hg|hg
  · rw [Finset.disjoint_iff_inter_eq_empty.mp ((p.fore_disjoint hg).symm.mono_right h.sub)]
    simp
  exact (Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl _) h.sub)).trans (p.thinCount hg)

lemma linear : IsL3 (p.block ∪ insert f p.d.board) := by
  rw [Finset.union_insert]
  constructor
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl|hh
    · exact h.size
    exact p.l3.card3 _ hh
  intro g hg e he hne
  rcases Finset.mem_insert.mp hg with h₁|h₁ <;> rcases Finset.mem_insert.mp he with h₂|h₂
  · exact (hne (h₁.trans h₂.symm)).elim
  · rw [h₁,Finset.inter_comm]
    exact h.limit h₂
  · rw [h₂];exact h.limit h₁
  exact p.l3.linear _ h₁ _ h₂ hne
end Berth


end Fleet
end Liu757


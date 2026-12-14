module

public import OPL.Liu757.RearGuard

@[expose] public section

/-!
# The actual three quotient systems, their label sets, and induction room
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


abbrev across (B : Family α) := p.block ∪ B

lemma rampCut (hn : n = 5 ∨ n = 6) : del (p.ramp n) (verts p.d.core) ⊂ p.ramp n := by
  rw [p.rampDel]
  refine ⟨p.rampSand n,fun h => ?_⟩
  have hm := h (Finset.mem_inter.mp (p.rampLeg p.legs.a0
    (show n ≠ 1 by rcases hn with rfl|rfl <;> decide))).1
  exact Finset.disjoint_left.mp (mem_del.mp hm).2 (Finset.mem_insert_self ..) (p.d.loc 1)

lemma eleven : p.d.sand.card + 11 = p.d.E.card := by
  rw [Nat.add_comm,←p.legs.eleven]
  exact inc_card_add_del ..

lemma oldPay : bill p.d.O p.d.sand + 22 = bill p.d.O p.d.E := by
  have h0 : bill p.d.O p.d.crowd = 22 := by
    have hs : p.d.crowd ⊆ p.d.O := p.legs.tag.trans Finset.inter_subset_right
    have hq : ∀ g ∈ p.d.crowd, fee p.d.O g = 2 := fun g hg => by
      simp [fee,p.d.src.lin.card3 _ (p.legs.tag hg),hs hg]
    rw [bill,Finset.sum_congr rfl hq,Finset.sum_const,p.legs.eleven]
    rfl
  have ht := bill_diff p.d.O p.d.cut.1
  change bill _ (p.d.E \ del p.d.E (verts p.d.core)) + _ = _ at ht
  rw [inc_del,h0] at ht
  omega

structure Depot (B C : Family α) (f : Finset α) : Prop where
  off : Disjoint (verts B) (verts p.d.core)
  ordinary : Disjoint (verts C) (verts p.d.core)
  sub : B ⊆ insert f p.d.sand
  new : f ∉ p.d.sand
  subset : verts B ⊆ verts p.d.E
  sizes : ∀ g ∈ B, 2 ≤ g.card ∧ g.card ≤ 3
  old : ∀ g ∈ p.d.sand, g ∈ C ↔ g ∈ p.d.O
  clean : ∀ e, e = p.left ∨ e = p.right → InQ (p.dye e C)
  lin : IsL3 (p.across C)

namespace Depot
variable {p : Fleet α} (h : p.Depot B C f)
include h
lemma side : p.across B ⊆ insert f p.mid := by
  rw [p.unroll]
  intro g hg
  rcases Finset.mem_union.mp hg with hg|hg
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hg)
  exact Finset.mem_insert.mpr ((Finset.mem_insert.mp (h.sub hg)).imp_right (Finset.mem_union_right _))

lemma names (hi : i ∈ verts (p.across B)) :
    i ∈ p.d.top ∨ i ∈ verts p.d.E \ verts p.d.core := by
  obtain ⟨e,he,hx⟩ := mem_verts.mp hi
  rcases Finset.mem_union.mp he with he|he
  · rcases Finset.mem_union.mp (p.fore he hx) with ht|ht
    · exact .inl ht
    exact .inr (Finset.mem_sdiff.mpr ⟨(p.outside (Finset.mem_union_right _ ht)).1,Finset.disjoint_left.mp p.dry' ht⟩)
  exact .inr (Finset.mem_sdiff.mpr ⟨h.subset (subset_verts he hx),
    Finset.disjoint_left.mp h.off (subset_verts he hx)⟩)

lemma smaller : (verts (p.across B)).card + 4 ≤ (verts p.d.E).card := by
  have hs : verts (p.across B) ⊆ p.d.top ∪ (verts p.d.E \ verts p.d.core) :=
    fun _ hi => Finset.mem_union.mpr (h.names hi)
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le ..)
  rw [p.d.head3, Finset.card_sdiff_of_subset (verts_mono p.d.inside),p.d.seven] at hc
  have := Finset.card_le_card (verts_mono p.d.inside)
  rw [p.d.seven] at this
  omega

lemma short : measure (p.across B) + 5 < measure p.d.E := by
  have h1 := (Finset.card_le_card h.sub).trans (Finset.card_insert_le ..)
  have h2 := Finset.card_union_le p.block B
  have := h.smaller
  have := p.eleven
  have := p.five
  unfold measure across at *
  omega

lemma labels (he : e = p.left ∨ e = p.right) (hg : g ∈ p.d.sand) :
    g ∈ p.dye e C ↔ g ∈ p.d.O := by
  have hx : g ∉ p.block := fun hi => Finset.disjoint_left.mp p.disjoin hi hg
  simp only [dye,Finset.mem_union,Finset.mem_erase,hx,and_false,false_or,h.old g hg]

lemma red (he : e = p.left ∨ e = p.right) : e ∉ p.dye e C := by
  have h0 : e ∉ C := Finset.disjoint_left.mp (p.split h.ordinary) (Finset.mem_insert_of_mem (p.marked he))
  simp [dye,h0]

lemma large (hg : g ∈ p.across B) : 2 ≤ g.card ∧ g.card ≤ 3 := by
  rcases Finset.mem_union.mp hg with hg|hg
  · rw [p.to3 hg];decide
  exact h.sizes _ hg

lemma adm (he : e = p.left ∨ e = p.right) : Admiss (p.dye e C) (p.across B) :=
  ⟨fun _ hg => Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) (h.large hg).1),
    fun _ hg => (h.large hg).2,(h.clean _ he).mono Finset.inter_subset_right⟩

lemma pay (he : e = p.left ∨ e = p.right) :
    bill (p.dye e C) (p.across B) = 11 + bill C B := by
  have ho : bill (p.dye e C) B = bill C B := by
    apply bill_agree
    intro g hg
    have hn : g ∉ p.block := fun hx => Finset.disjoint_left.mp (p.split h.off) hx hg
    simp [dye,hn]
  have hm : e ∈ p.block := Finset.mem_insert_of_mem (p.marked he)
  have ha := (h.adm he).bill_ordinary (Finset.subset_inter
    ((Finset.erase_subset e p.block).trans (Finset.subset_union_left (s₁:=p.block) (s₂:=B)))
    (show p.block.erase e ⊆ p.dye e C from Finset.subset_union_left))
  have ht := Finset.add_sum_erase p.block (fee (p.dye e C)) hm
  rw [fee_mark (p.to3 hm) (h.red he)] at ht
  rw [Finset.card_erase_of_mem hm,p.five] at ha
  rw [across,bill_add _ (p.split h.off),ho]
  unfold bill at *
  omega
end Depot

end Fleet
end Liu757


module

public import OPL.Liu757.Prospect

@[expose] public section

/-!
# A terminal pair crossing both sides: the real changed row and its exact bill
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


def inset (x y w : α) : Family α := insert {x,y} (p.d.sand.erase {x,y,w})

structure Nip (x y w : α) : Prop where
  xw : x ∈ p.W
  yz : y ∈ p.Z
  out : w ∉ p.tips
  paid : {x,y,w} ∈ p.d.board

namespace Nip
variable {p : Fleet α} {w : α} (h : p.Nip x y w)
include h

lemma xt : x ∈ p.tips := Finset.mem_union_left _ h.xw
lemma yt : y ∈ p.tips := Finset.mem_union_right _ h.yz
lemma ne : x ≠ y := fun he => Finset.disjoint_left.mp p.free h.xw (he.symm ▸ h.yz)
lemma wt : w ≠ x := fun he => h.out (he.symm ▸ h.xt)
lemma wy : w ≠ y := fun he => h.out (he.symm ▸ h.yt)

lemma sub : ({x,y} : Finset α) ⊆ p.tips :=
  Finset.insert_subset_iff.mpr ⟨h.xt,Finset.singleton_subset_iff.mpr h.yt⟩

lemma two : ({x,y} : Finset α).card = 2 := Finset.card_pair h.ne
lemma old : {x,y,w} ∈ p.d.sand := (Finset.mem_inter.mp h.paid).1
lemma wr : w ∉ verts p.d.core :=
  Finset.disjoint_left.mp (mem_del.mp h.old).2 (by simp)

lemma new : {x,y} ∉ p.d.sand := fun hh => p.emptyRoad h.sub
  (Finset.mem_insert_of_mem (Finset.mem_union_right _ hh))
lemma outside : {x,y} ∉ p.d.board := fun hh => h.new (Finset.mem_inter.mp hh).1
lemma keep : {x,y} ∈ p.inset x y w := Finset.mem_insert_self ..
lemma fresh : {x,y,w} ∉ p.block := Finset.disjoint_right.mp p.disjoin h.old

lemma cover : ∀ g ∈ p.d.sand, g ∉ p.inset x y w → ({x,y}:Finset α) ⊆ g := by
  intro g hg hn
  have he : g = {x,y,w} := by
    by_contra he
    exact hn (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hg⟩))
  rw [he];simp

lemma cleanPair : ∀ g ∈ p.inset x y w ∩ p.d.board, ¬ ({x,y}:Finset α) ⊆ g := by
  intro g hg hs
  obtain ⟨hg,ho⟩ := Finset.mem_inter.mp hg
  have hh := linear_eq p.ring.ok.l3 ho h.paid (hs (by simp)) (by simp)
    (hs (by simp : y ∈ ({x,y} : Finset α))) (by simp) h.ne
  exact (Finset.mem_erase.mp ((Finset.mem_insert.mp hg).resolve_left
    (fun hg => h.outside (hg ▸ ho)))).1 hh

lemma billpair : bill p.d.board (p.inset x y w) = bill p.d.O p.d.sand + 2 := by
  have h0 : bill p.d.board p.d.sand = bill p.d.O p.d.sand := bill_agree p.initial.old
  have hm : fee p.d.board {x,y,w} = 2 := by
    simp [fee,p.ring.ok.l3.card3 _ h.paid,h.paid]
  have hx := Finset.add_sum_erase p.d.sand (fee p.d.board) h.old
  rw [hm] at hx
  rw [←h0,inset,bill,Finset.sum_insert (show ({x,y} : Finset α) ∉ p.d.sand.erase {x,y,w}
    from fun hh => h.new (Finset.mem_of_mem_erase hh)),fee_pair _ h.two]
  unfold bill
  omega
end Nip

end Fleet
end Liu757


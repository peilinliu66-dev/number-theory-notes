module

public import OPL.Liu757.Outport

@[expose] public section

/-!
# Accounting for all five interior rows and the choice of mark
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

lemma distinct {j k : Fin 7} (ha : p.d.Leg j U) (hb : p.d.Leg k V) (hn : j ≠ k) :
    insert (p.d.ρ (Masts.hinge j)) U ≠ insert (p.d.ρ (Masts.hinge k)) V := by
  rw [←ha.map,←hb.map]
  exact fun he => ha.dif hb hn (p.smooth.inj ha.arm.edge hb.arm.edge he)

lemma lr : p.left ≠ p.right := p.distinct p.legs.a0 p.legs.a1 (by decide)
lemma lp : p.left ≠ p.port := p.distinct p.legs.a0 p.legs.a3 (by decide)
lemma ls : p.left ≠ p.star := p.distinct p.legs.a0 p.legs.a4 (by decide)
lemma rp : p.right ≠ p.port := p.distinct p.legs.a1 p.legs.a3 (by decide)
lemma rs : p.right ≠ p.star := p.distinct p.legs.a1 p.legs.a4 (by decide)
lemma ps : p.port ≠ p.star := p.distinct p.legs.a3 p.legs.a4 (by decide)


lemma topfree : p.d.top ∉ p.cargo := fun hh =>
  Finset.disjoint_left.mp p.smooth.apart (Finset.mem_insert_self ..) (p.force hh)
lemma out : p.d.top ∉ p.jaws :=
  fun hh => p.topfree (Finset.mem_union_left _ hh)

lemma jaw4 : p.jaws.card = 4 := by
  unfold jaws
  rw [Finset.card_insert_of_notMem (by simp [p.lr,p.lp,p.ls]),
    Finset.card_eq_three.mpr ⟨_,_,_,p.rp,p.rs,p.ps,rfl⟩]

lemma five : p.block.card = 5 := by rw [block,Finset.card_insert_of_notMem p.out,p.jaw4]
lemma marked (he : e = p.left ∨ e = p.right) : e ∈ p.jaws :=
  he.elim (fun h => h.symm ▸ Finset.mem_insert_self ..)
    (fun h => h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
lemma to3 (he : e ∈ p.block) : e.card = 3 := p.lin.card3 _ (p.green he)

lemma fouls (he : e ∈ p.block) : ¬Disjoint e p.d.top := by
  simp only [block,jaws,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · exact Finset.not_disjoint_iff.mpr ⟨_,Finset.mem_insert_self ..,Finset.mem_insert_self ..⟩
  · exact Finset.not_disjoint_iff.mpr ⟨_,Finset.mem_insert_self ..,Finset.mem_insert_self ..⟩
  · exact Finset.not_disjoint_iff.mpr ⟨_,Finset.mem_insert_self ..,Finset.mem_insert_self ..⟩
  · exact Finset.not_disjoint_iff.mpr ⟨_,Finset.mem_insert_self ..,by simp [top]⟩
  exact Finset.not_disjoint_iff.mpr ⟨_,Finset.mem_insert_self ..,by simp [top]⟩

lemma split (ho : Disjoint (verts B) (verts p.d.core)) : Disjoint p.block B := by
  apply Finset.disjoint_left.mpr
  intro e he hh
  exact p.fouls he (ho.mono (subset_verts hh) p.keel)

lemma disjoin : Disjoint p.block p.d.sand := p.split (p.d.sea_far (Finset.Subset.refl _))
lemma separated' : Disjoint p.jaws p.d.sand := p.disjoin.mono_left (Finset.subset_insert ..)

def dye (e : Finset α) (B : Family α) : Family α := p.block.erase e ∪ B

lemma shade (he : e = p.left ∨ e = p.right) :
    ∃ L : Finset α, (L = p.U ∨ L = p.V) ∧ p.block.erase e = p.skein L := by
  have ht : e ≠ p.d.top := fun hh => p.out (hh ▸ p.marked he)
  rcases he with rfl|rfl
  · refine ⟨p.V,.inr rfl,?_⟩
    ext g
    simp only [block,jaws,skein,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    change _ ↔ g = p.d.top ∨ g = p.right ∨ g = p.port ∨ g = p.star
    have := p.lr;have := p.lp;have := p.ls
    grind
  refine ⟨p.U,.inl rfl,?_⟩
  ext g
  simp only [block,jaws,skein,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
  change _ ↔ g = p.d.top ∨ g = p.left ∨ g = p.port ∨ g = p.star
  have := p.lr;have := p.rp;have := p.rs
  grind

lemma l3 : IsL3 (p.block ∪ p.d.board) := by
  apply p.lin.mono
  apply Finset.union_subset p.green
  intro e he
  obtain ⟨he,ho⟩ := Finset.mem_inter.mp he
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,
    Finset.mem_inter.mpr ⟨p.d.sand_in he,ho⟩,p.d.sand_eq he⟩)

lemma narrowed (he : e = p.left ∨ e = p.right)
    (hb : Disjoint (verts B) (verts p.d.core)) (hq : InQ B)
    (hl : IsL3 (p.block ∪ B)) (hr : ∀ L, L = p.U ∨ L = p.V → 2 < railRank B (p.T ∪ p.I ∪ L)) :
    InQ (p.dye e B) := by
  have hi := hl.mono (Finset.union_subset_union (Finset.erase_subset e p.block) (Finset.Subset.refl _))
  obtain ⟨L,hl,ht⟩ := p.shade he
  unfold dye
  rw [ht] at hi ⊢
  apply p.mooring _ hb hq hi (hr _ hl)
  rcases hl with rfl|rfl
  · exact p.legs.a0.off
  exact p.legs.a1.off

lemma base (he : e = p.left ∨ e = p.right) : InQ (p.dye e p.d.board) :=
  p.narrowed he (p.d.sea_far Finset.inter_subset_left) p.ring.ok p.l3
    (fun _ _ => p.pick.j3.trans_le (rail_mono _ Finset.subset_union_left))

end Fleet
end Liu757

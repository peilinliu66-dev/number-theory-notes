module

public import OPL.Liu757.NoNip

@[expose] public section

/-!
# No old exterior ordinary edge can touch more than one of the four tips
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


lemma oneSide (he : e ∈ p.d.board) (h : p.d.Leg n U) (hx : x ∈ e) (hy : y ∈ e)
    (ha : x ∈ U) (hb : y ∈ U) : x = y := by
  by_contra hn
  obtain ⟨hh,ho⟩ := Finset.mem_inter.mp he
  have ht := linear_eq p.d.src.lin (Finset.mem_inter.mpr ⟨(mem_del.mp hh).1,ho⟩)
    (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h.arm.edge).1,h.hue p.hw⟩)
    hx (Finset.mem_insert_of_mem ha) hy (Finset.mem_insert_of_mem hb) hn
  exact Finset.disjoint_left.mp (mem_del.mp hh).2 (ht.symm ▸ Finset.mem_insert_self ..) (p.d.loc n)

lemma twoSides (he : e ∈ p.d.board) (hx : x ∈ e) (hy : y ∈ e) (ha : x ∈ p.W) (hb : y ∈ p.Z) : False := by
  have hn : x ≠ y := fun hh => Finset.disjoint_left.mp p.free ha (hh.symm ▸ hb)
  have hs : ({x,y}:Finset α) ⊆ e := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  have hc := Finset.card_sdiff_of_subset hs
  rw [p.ring.ok.l3.card3 _ he,Finset.card_pair hn] at hc
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hc
  have hh : e = {x,y,w} := by rw [←Finset.sdiff_union_of_subset hs,hw];ext;simp;tauto
  subst e
  refine Nip.impossible (p:=p) (x:=x) (y:=y) (w:=w) ⟨ha,hb,?_,he⟩
  intro hw
  exact p.emptyRoad (Finset.insert_subset (Finset.mem_union_left _ ha)
    (Finset.insert_subset (Finset.mem_union_right _ hb) (Finset.singleton_subset_iff.mpr hw)))
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_inter.mp he).1))

theorem thin (he : e ∈ p.d.board) (hx : x ∈ e) (hy : y ∈ e)
    (ha : x ∈ p.tips) (hb : y ∈ p.tips) : x = y := by
  rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
  · exact p.oneSide he p.legs.a2 hx hy ha hb
  · exact (p.twoSides he hx hy ha hb).elim
  · exact (p.twoSides he hy hx hb ha).elim
  exact p.oneSide he p.legs.a5 hx hy ha hb

lemma thinCount (he : e ∈ p.d.board) : (e ∩ p.tips).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact p.thin he (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
    (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2


end Fleet
end Liu757


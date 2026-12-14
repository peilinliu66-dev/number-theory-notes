module

public import OPL.Liu757.FourArms

@[expose] public section

/-!
# The compact three-arm cover cannot host an ordinary obstruction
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

abbrev bay (R₀ : Finset α) := insert p.d.point R₀
def skein (R₀ : Finset α) : Family α := {p.d.top,p.bay R₀,p.port,p.star}

lemma does_not_meet : Disjoint p.port p.star := by
  rw [port,star,Finset.disjoint_insert_left,Finset.disjoint_insert_right]
  exact ⟨fun hi => (Finset.mem_insert.mp hi).elim (p.d.nodup (by decide))
    (p.legs.a4.avoids _),p.legs.a3.avoids _,p.ring.d3⟩

lemma keel : p.d.top ⊆ verts p.d.core :=
  (subset_verts (show p.d.top ∈ p.d.fixed from Finset.mem_insert_self ..)).trans p.d.internal

lemma guide {L : Finset α} (hs : Disjoint L (verts p.d.core))
    (hb : Disjoint (verts B) (verts p.d.core)) (he : e ∈ p.skein L ∪ B) :
    (p.d.point ∈ e → e = p.d.top ∨ e = p.bay L) ∧
    (p.d.ρ 2 ∈ e → e = p.d.top ∨ e = p.port) ∧
    (p.d.ρ 3 ∈ e → e = p.d.top ∨ e = p.star) := by
  have hn (j : Fin 7) : p.d.ρ j ∉ L := fun hi => Finset.disjoint_left.mp hs hi (p.d.loc j)
  rcases Finset.mem_union.mp he with he|he
  · simp only [skein,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl
    all_goals simp [bay,point,port,star,hn,p.legs.a3.avoids,p.legs.a4.avoids]
  have ha (j : Fin 7) : p.d.ρ j ∉ e :=
    fun hi => Finset.disjoint_left.mp hb (subset_verts he hi) (p.d.loc _)
  simp [point,ha]

lemma rear {L : Finset α} (hs : Disjoint L (verts p.d.core))
    (hb : Disjoint (verts B) (verts p.d.core)) (hQ : InQ B) (ha : Hazard (p.skein L ∪ B) D) :
    p.d.top ∈ D := by
  by_contra hn
  apply ha.avoid hQ
  intro e he
  rcases Finset.mem_union.mp (ha.sub he) with hh|hh
  · simp only [skein,Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl|rfl|rfl|rfl
    · contradiction
    · exact (hn (ha.press he (Finset.mem_insert_self ..) (fun _ hg hi =>
        ((p.guide hs hb hg).1 hi).symm))).elim
    · exact (hn (ha.press he (Finset.mem_insert_self ..) (fun _ hg hi =>
        ((p.guide hs hb hg).2.1 hi).symm))).elim
    exact (hn (ha.press he (Finset.mem_insert_self ..) (fun _ hg hi =>
      ((p.guide hs hb hg).2.2 hi).symm))).elim
  exact hh

lemma mooring {L : Finset α} (hs : Disjoint L (verts p.d.core))
    (hb : Disjoint (verts B) (verts p.d.core)) (hQ : InQ B)
    (h3 : IsL3 (p.skein L ∪ B)) (ht : 2 < railRank B (p.T ∪ p.I ∪ L)) :
    InQ (p.skein L ∪ B) := by
  by_contra hn
  obtain ⟨D,ha⟩ := hazard h3 hn
  have he := p.rear hs hb hQ ha
  have h1 : p.d.point ∈ p.d.top := Finset.mem_insert_self ..
  have h2 : p.d.ρ 2 ∈ p.d.top := by simp [top]
  have h3' : p.d.ρ 3 ∈ p.d.top := by simp [top]
  have gt := fun g hg => (p.guide hs hb (e:=g) hg).1
  have gu := fun g hg => (p.guide hs hb (e:=g) hg).2.1
  have gv := fun g hg => (p.guide hs hb (e:=g) hg).2.2
  have hs₁ := ha.press he h1 gt
  have hs₂ := ha.press he h2 gu
  have hs₃ := ha.press he h3' gv
  have hd := ha.bad.resolve_right (by
    intro hm
    apply hm.beam he _ hs₂ h2 (Finset.mem_insert_self ..) hs₃ h3'
      (Finset.mem_insert_self ..) p.does_not_meet
    intro i hi
    simp only [top,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact ha.exact he h1 gt
    · exact ha.exact he h2 gu
    exact ha.exact he h3' gv)
  have hk : D \ B ⊆ p.skein L := fun g hg =>
    (Finset.mem_union.mp (ha.sub (Finset.mem_sdiff.mp hg).1)).resolve_right (Finset.mem_sdiff.mp hg).2
  have hm : (D \ B).card ≤ 4 := by
    apply le_trans (Finset.card_le_card hk)
    unfold skein
    iterate 3
      apply le_trans (Finset.card_insert_le ..)
      apply Nat.add_le_add_right
    simp
  let Y := p.T ∪ p.I ∪ L
  have hy : Y ⊆ verts D := Finset.union_subset (Finset.union_subset
    ((Finset.subset_insert ..).trans (subset_verts hs₂))
    ((Finset.subset_insert ..).trans (subset_verts hs₃)))
    ((Finset.subset_insert ..).trans (subset_verts hs₁))
  have hdY : Disjoint Y (verts p.d.core) := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨p.legs.a3.off,p.legs.a4.off⟩,hs⟩
  have hv : Y ∪ verts (D ∩ B) ⊆ verts D := Finset.union_subset hy (verts_mono Finset.inter_subset_left)
  have ho := (Finset.disjoint_union_left.mpr ⟨hdY,hb.mono_left
    (verts_mono (show D ∩ B ⊆ B from Finset.inter_subset_right))⟩).mono_right p.keel
  have hu := Finset.card_le_card (Finset.union_subset hv (subset_verts he))
  rw [Finset.card_union_of_disjoint ho,p.d.head3] at hu
  have hr := rail_le (show D ∩ B ⊆ B from Finset.inter_subset_right) Y
  unfold rankBill at hr
  have := Finset.card_sdiff_add_card_inter D B
  change 2 < railRank B Y at ht
  omega

end Fleet
end Liu757

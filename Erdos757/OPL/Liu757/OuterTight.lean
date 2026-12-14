module

public import OPL.Liu757.OutsideBill

@[expose] public section

/-!
# Equality in the external estimate would separate the two arms
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma Packing.duo (hp : Packing P) (hb : B ∈ P) (hd : D ∈ P)
    (hn : B ≠ D) (hx : x ∈ verts B) (hy : y ∈ verts D) :
    Compatible (total P) x y := by
  classical
  let A : Family α → Family α := fun F =>
    if F = B then {{x}} else if F = D then {{y}} else ∅
  have hc : ∀ F ∈ P, Can F (A F) := by
    intro F hf
    have hi := hp.piece _ hf
    by_cases h : F = B
    · subst F; simp only [A,ite_true]
      obtain ⟨T,ht,hx'⟩ := hi.crit.available hi.clean hx
      exact can_single.mpr ⟨T,ht,⟨x,Finset.mem_inter.mpr ⟨by simp,hx'⟩⟩⟩
    by_cases h' : F = D
    · subst F; simp only [A,h,ite_false,ite_true]
      obtain ⟨T,ht,hy'⟩ := hi.crit.available hi.clean hy
      exact can_single.mpr ⟨T,ht,⟨y,Finset.mem_inter.mpr ⟨by simp,hy'⟩⟩⟩
    simpa [A,h,h'] using can_empty hi.clean
  have hl : ∀ e ∈ ({{x},{y}} : Family α), ∃ F ∈ P, e ∈ A F := by
    intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · exact ⟨B,hb,by simp [A]⟩
    exact ⟨D,hd,by simp [A,hn.symm]⟩
  obtain ⟨T,ht,hx',hy'⟩ := can_both.mp (hp.merge_minima hc hl)
  obtain ⟨a,ha⟩ := hx'
  obtain ⟨b,hb⟩ := hy'
  simp only [Finset.mem_inter,Finset.mem_singleton] at ha hb
  exact ⟨T,ht,ha.1 ▸ ha.2,hb.1 ▸ hb.2⟩

namespace ArmTest
variable (h : ArmTest O E Q Z C v x y e f g M P)
include h


lemma ceiling : pot (insert (endsC C) O) M ≤ 2 := by
  have ht := h.price h.at_most
  split at ht <;> omega

lemma same (hp : 2 ≤ pot (insert (endsC C) O) M) :
    total P = M ∧ 2 ≤ (foreign E (verts C) P).card := by
  have ht := h.price h.at_most
  have hj := h.price (le_refl _)
  have hj' : (M \ total P).card = 0 := by split at ht <;> omega
  refine ⟨Finset.eq_of_subset_of_card_le h.rd.sub ?_,by split at hj <;> omega⟩
  have := Finset.card_sdiff_add_card_eq_card h.rd.sub
  omega

lemma different (hp : 2 ≤ pot (insert (endsC C) O) M) :
    ∃ D ∈ P, ∃ B ∈ P, D ≠ B ∧ f ∈ D ∧ g ∈ B := by
  obtain ⟨B,hb,hbf⟩ := mem_total.mp h.fb
  obtain ⟨D,hd,hdg⟩ := mem_total.mp h.gb
  refine ⟨B,hb,D,hd,?_,hbf,hdg⟩
  rintro rfl
  have hs : foreign E (verts C) P ⊆ {B} := by
    intro A ha
    have hh := (mem_foreign.mp ha).1
    apply Finset.mem_singleton.mpr
    by_contra hn
    have hi := Finset.disjoint_left.mp (h.rd.edges hh hb hn)
    exact (h.tip ha).2.elim (fun hg => hi hg hbf) (fun hg => hi hg hdg)
  have := (h.same hp).2
  have hh := Finset.card_le_card hs
  rw [Finset.card_singleton] at hh
  omega

lemma narrow (hp : 2 ≤ pot (insert (endsC C) O) M) :
    τ (backRows E C) + 2 ≤ τ M ∧ endsC C ∉ M := by
  obtain ⟨D,hd,B,hb,hn,hf,hg⟩ := h.different hp
  have hx := subset_verts hf h.f0.tip
  have hy := subset_verts hg h.g0.tip
  have hh := h.rd.toPacking.duo hd hb hn hx hy
  rw [(h.same hp).1] at hh
  obtain ⟨T,ht,hx',hy'⟩ := hh
  have hu : ({x,y}: Finset α) ⊆ T :=
    Finset.insert_subset hx' (Finset.singleton_subset_iff.mpr hy')
  have hs : IsTransversal (backRows E C) (T \ {x,y}) := by
    intro i hi
    obtain ⟨j,hj⟩ := ht.1 i (h.lowerM (Finset.mem_union_left _ hi))
    obtain ⟨hj,hj'⟩ := Finset.mem_inter.mp hj
    have hl : ({x,y}: Finset α) ⊆ verts C :=
      Finset.insert_subset h.rot.vc (Finset.singleton_subset_iff.mpr h.rot.rot.vc)
    exact ⟨_,Finset.mem_inter.mpr ⟨hj,Finset.mem_sdiff.mpr ⟨hj',
      fun hh => Finset.disjoint_left.mp (mem_del.mp hi).2 hj (hl hh)⟩⟩⟩
  have hk := Finset.card_sdiff_add_card_eq_card hu
  rw [Finset.card_pair h.xy,ht.2] at hk
  exact ⟨by have := tau_le hs;omega,fun hi => Finset.disjoint_left.mp
    (h.rd.edges hd hb hn) (h.lid hi hd (.inl hf)) (h.lid hi hb (.inr hg))⟩

end ArmTest
end Liu757

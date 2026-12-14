module

public import OPL.Liu757.OuterRate

@[expose] public section

/-!
# Keeping both arms in a reduction
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


structure ArmTest (O E Q : Family α) (Z : Finset α) (C : Family α)
    (v x y : α) (e f g : Finset α) (M : Family α) (P : Collection α) : Prop
    extends Branch O E Q Z C v x y e f g where
  lowerM : paired E C f g ⊆ M
  upperM : M ⊆ crown E C f g
  rd : Reduces M P
  must : M \ backRows E C ⊆ total P

namespace ArmTest
variable (h : ArmTest O E Q Z C v x y e f g M P)
include h


lemma fb : f ∈ total P :=
  h.must (Finset.mem_sdiff.mpr ⟨h.lowerM (Finset.mem_union_right _ (by simp)),h.rot.efresh⟩)
lemma gb : g ∈ total P :=
  h.must (Finset.mem_sdiff.mpr ⟨h.lowerM (Finset.mem_union_right _ (by simp)),h.rot.rot.efresh⟩)

lemma sideline (hd : D ∈ P) (hi : I ∈ D) :
    I ∈ backRows E C ∨ I = f ∨ I = g ∨ I = endsC C := by
  have hu := h.upperM (h.rd.sub (sub_total hd hi))
  simp only [crown,paired,Finset.mem_insert,Finset.mem_union,Finset.mem_singleton] at hu
  tauto

lemma lid (hu : endsC C ∈ M) (hd : D ∈ P) (hf : f ∈ D ∨ g ∈ D) :
    endsC C ∈ D := by
  have hc : endsC C ∈ total P :=
    h.must (Finset.mem_sdiff.mpr ⟨hu, fun hh => h.extra (Finset.mem_union_left _ hh)⟩)
  have hi : ¬ Disjoint (endsC C) (verts (total {D})) := by
    rw [total_singleton]
    apply Finset.not_disjoint_iff.mpr
    exact hf.elim (fun hh => ⟨x,h.rot.ve,subset_verts hh h.f0.tip⟩)
      (fun hh => ⟨y,h.rot.rot.ve,subset_verts hh h.g0.tip⟩)
  have hh := h.rd.toPacking.inherited (Finset.singleton_subset_iff.mpr hd) hc hi
  rwa [total_singleton] at hh

lemma tip (hd : D ∈ foreign E (verts C) P) :
    ¬PairCompatible D ∧ (f ∈ D ∨ g ∈ D) := by
  obtain ⟨hd,hb⟩ := mem_foreign.mp hd
  obtain ⟨i,hi,hne⟩ := Finset.not_subset.mp hb
  have hu : D ⊆ M := (sub_total hd).trans h.rd.sub
  have hh := (h.sideline hd hi).resolve_left hne
  have hfg : f ∈ D ∨ g ∈ D := by
    rcases hh with rfl|rfl|rfl
    · exact .inl hi
    · exact .inr hi
    obtain ⟨A,ha,hf⟩ := mem_total.mp h.fb
    have he : A = D := by
      by_contra hn
      exact Finset.disjoint_left.mp (h.rd.disj ha hd hn)
        (subset_verts hf h.f0.tip) (subset_verts hi h.rot.ve)
    exact .inl (he ▸ hf)
  refine ⟨?_,hfg⟩
  by_cases hn : endsC C ∈ M
  · have hp : Pendant D (endsC C) v :=
      ⟨h.lid hn hd hfg,h.ve,fun ha => h.crownTip.only (h.upperM (hu ha))⟩
    exact hp.fails (by rw [h.three];decide)
  have hm : D ⊆ paired E C f g := fun i hi =>
    (Finset.mem_insert.mp (h.upperM (hu hi))).resolve_left (by
      intro he; exact hn (he ▸ hu hi))
  rintro hpc
  rcases hfg with hf|hg
  · have hl := hpc.not_tip (subset_verts hf h.f0.tip) (fun hh => h.large (h.pair_under.1 (hm hh)))
    have := hl.trans ((deg_subset hm _).trans (h.low_pair h.rot.vc))
    omega
  have hl := hpc.not_tip (subset_verts hg h.g0.tip) (fun hh => h.large (h.pair_under.1 (hm hh)))
  have := hl.trans ((deg_subset hm _).trans (h.low_pair h.rot.rot.vc))
  omega

lemma forced (hd : D ∈ foreign E (verts C) P) :
    margin O E C D ≤ 6 :=
  h.foreignRate (((sub_total (mem_foreign.mp hd).1).trans h.rd.sub).trans h.upperM)
    (h.rd.piece _ (mem_foreign.mp hd).1) (h.tip hd).1

lemma at_most : (foreign E (verts C) P).card ≤ 2 := by
  obtain ⟨B,hb,hbf⟩ := mem_total.mp h.fb
  obtain ⟨D,hd,hdg⟩ := mem_total.mp h.gb
  have hs : foreign E (verts C) P ⊆ {B,D} := by
    intro A ha
    have hh := (mem_foreign.mp ha).1
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases (h.tip ha).2 with hf|hg
    · exact .inl (by by_contra hn;exact Finset.disjoint_left.mp (h.rd.edges hh hb hn) hf hbf)
    exact .inr (by by_contra hn;exact Finset.disjoint_left.mp (h.rd.edges hh hd hn) hg hdg)
  exact (Finset.card_le_card hs).trans ((Finset.card_insert_le ..).trans_eq
    (by rw [Finset.card_singleton]))

end ArmTest
end Liu757

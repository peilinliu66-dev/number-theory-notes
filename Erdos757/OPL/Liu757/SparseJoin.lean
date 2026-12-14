module

public import OPL.Liu757.Banks

@[expose] public section

/-!
# Gluing sparse families at a single point; counting instead of embedding lists
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


/-- The gap and exclusion clauses on a particular selected family. -/
def Secure (D : Family α) : Prop := D.card + 2 ≤ (verts D).card ∧ ¬Avatar D

lemma secure_three (h : D.card + 3 ≤ (verts D).card) : Secure D :=
  ⟨by omega,fun ha => by have := ha.size;omega⟩

lemma InQ.secure (h : InQ E) (hs : D ⊆ E) (hn : D.Nonempty) : Secure D := by
  refine ⟨h.gap _ hs hn,?_⟩
  rintro (⟨f,hf,rfl⟩|⟨f,hf,rfl⟩)
  · exact f7_iff.mp h.f7 _ hf hs
  exact q8_iff.mp h.q8 _ hf hs

lemma InQ.build (hc : IsL3 E)
    (hp : ∀ D ⊆ E, D.Nonempty → Secure D) : InQ E := by
  refine ⟨hc,f7_iff.mpr ?_,q8_iff.mpr ?_,fun D hs hn => (hp D hs hn).1⟩
  · intro φ hi hs
    have hv : Avatar (printRows φ Liu757.f7) := .inl ⟨φ,hi,rfl⟩
    exact (hp _ hs (Finset.card_pos.mp ((show 0 < 5 by decide).trans_le hv.size.1))).2 hv
  intro φ hi hs
  have hv : Avatar (printRows φ Liu757.q8) := .inr ⟨φ,hi,rfl⟩
  exact (hp _ hs (Finset.card_pos.mp ((show 0 < 5 by decide).trans_le hv.size.1))).2 hv

lemma deck_width (hs : D ⊆ A ∪ B) : D.card ≤ (D ∩ A).card + (D ∩ B).card := by
  have hh : D ⊆ (D ∩ A) ∪ (D ∩ B) := by
    intro i hi
    rcases Finset.mem_union.mp (hs hi) with ha|hb
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hi,ha⟩)
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hi,hb⟩)
  exact (Finset.card_le_card hh).trans (Finset.card_union_le ..)

lemma single_bill (D : Family α) (hc : (verts A ∩ verts B).card ≤ 1) :
    (verts (D ∩ A)).card + (verts (D ∩ B)).card ≤ (verts D).card + 1 := by
  rw [←Finset.card_union_add_card_inter]
  exact Nat.add_le_add (Finset.card_le_card (Finset.union_subset
    (verts_mono Finset.inter_subset_left) (verts_mono Finset.inter_subset_left)))
    ((Finset.card_le_card (Finset.inter_subset_inter (verts_mono Finset.inter_subset_right)
      (verts_mono Finset.inter_subset_right))).trans hc)

lemma InQ.at_point (ha : InQ A) (hb : InQ B) (hc : (verts A ∩ verts B).card ≤ 1) :
    InQ (A ∪ B) := by
  have hh : ∀ e ∈ A, ∀ f ∈ B, (e ∩ f).card ≤ 1 := fun e he f hf =>
    (Finset.card_le_card (Finset.inter_subset_inter (subset_verts he) (subset_verts hf))).trans hc
  refine InQ.build ⟨fun e he => (Finset.mem_union.mp he).elim
    (ha.l3.card3 _) (hb.l3.card3 _),?_⟩ ?_
  · intro e he f hf hn
    rcases Finset.mem_union.mp he with he|he <;> rcases Finset.mem_union.mp hf with hf|hf
    · exact ha.l3.linear _ he _ hf hn
    · exact hh _ he _ hf
    · rw [Finset.inter_comm];exact hh _ hf _ he
    exact hb.l3.linear _ he _ hf hn
  intro D hs hn
  by_cases hx : D ⊆ A
  · exact ha.secure hx hn
  by_cases hy : D ⊆ B
  · exact hb.secure hy hn
  obtain ⟨e,he,hne⟩ := Finset.not_subset.mp hx
  obtain ⟨f,hf,hnf⟩ := Finset.not_subset.mp hy
  have hx' := ha.gap (D ∩ A) Finset.inter_subset_right
    ⟨f,Finset.mem_inter.mpr ⟨hf,(Finset.mem_union.mp (hs hf)).resolve_right hnf⟩⟩
  have hy' := hb.gap (D ∩ B) Finset.inter_subset_right
    ⟨e,Finset.mem_inter.mpr ⟨he,(Finset.mem_union.mp (hs he)).resolve_left hne⟩⟩
  have hh := deck_width hs
  have hd := single_bill D hc
  exact secure_three (by omega)
end Liu757

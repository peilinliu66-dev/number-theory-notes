module

public import OPL.Liu757.Avatar

@[expose] public section

/-!
# The two ways a finite obstruction can meet a circuit
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


structure Figure (O E A : Family α) : Prop where
  toAvatar : Avatar A
  sub : A ⊆ E ∩ O

def CommonRow (Z : Finset α) (A B : Family α) : Prop :=
  A ∩ B = {Z} ∧ verts A ∩ verts B = Z

lemma CommonRow.symm (h : CommonRow Z A B) : CommonRow Z B A := by
  unfold CommonRow; rwa [Finset.inter_comm B,Finset.inter_comm (verts B)]

lemma Figure.size (h : Figure O E A) : 5 ≤ A.card ∧ A.card ≤ 6 ∧ (verts A).card = A.card + 2 := h.toAvatar.size
lemma Figure.proper (h : Figure O E A) (hs : D ⊂ A) (hd : 2 ≤ D.card) : D.card + 3 ≤ (verts D).card := h.toAvatar.proper hs hd
lemma Figure.degree (h : Figure O E A) (hx : x ∈ verts A) : 2 ≤ deg A x ∧ deg A x ≤ 3 := h.toAvatar.degree hx

lemma Figure.inside (h : Figure O E A) : A ⊆ E :=
  h.sub.trans Finset.inter_subset_left

lemma Figure.mark (h : Figure O E A) (w : Glow O E Q Z) : Z ∈ A := by
  by_contra hn
  have hs : A ⊆ E ∩ Q := by
    intro e he
    obtain ⟨he',ho⟩ := Finset.mem_inter.mp (h.sub he)
    exact Finset.mem_inter.mpr ⟨he',w.tagged ho (fun hh => hn (hh ▸ he))⟩
  rcases h.toAvatar with ⟨φ,hi,rfl⟩|⟨φ,hi,rfl⟩
  · exact f7_iff.mp w.admiss.ordinary.f7 _ hi hs
  exact q8_iff.mp w.admiss.ordinary.q8 _ hi hs

lemma Figure.no_circuit (h : Figure O E A) (w : Glow O E Q Z)
    (hc : GapCircuit (E ∩ O) C) (hs : C ⊆ A) : False := by
  have hlo := hc.many w.lin
  have hd := hc.low
  by_cases he : C = A
  · subst C; have := h.size; omega
  have := h.proper ⟨hs,fun hs' => he (Finset.Subset.antisymm hs hs')⟩ hlo
  omega

lemma Figure.no_nesting (h : Figure O E A) (b : Figure O E B) (hs : B ⊆ A) : B = A := by
  by_cases he : B = A
  · exact he
  have := b.size
  have := h.proper ⟨hs,fun hs' => he (Finset.Subset.antisymm hs hs')⟩ (by omega)
  omega

lemma Figure.sole (h : Figure O E A) (w : Glow O E Q Z) (hm : Z ∈ B)
    (hh : (verts A ∩ verts B).card ≤ (A ∩ B).card + 2) (hne : ¬ A ⊆ B) :
    CommonRow Z A B := by
  have hz := h.mark w
  have h₁ : A ∩ B ⊂ A := ⟨Finset.inter_subset_left,fun hs => hne
    (hs.trans Finset.inter_subset_right)⟩
  have h₂ := Finset.card_le_card (show verts (A ∩ B) ⊆ verts A ∩ verts B from
    Finset.subset_inter (verts_mono Finset.inter_subset_left) (verts_mono Finset.inter_subset_right))
  have h₃ : (A ∩ B).card ≤ 1 := by
    by_contra! ht
    have := h.proper h₁ ht
    omega
  have hzb : Z ⊆ verts A ∩ verts B := Finset.subset_inter (subset_verts hz) (subset_verts hm)
  have hzt : ({Z} : Family α) ⊆ A ∩ B :=
    Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hz,hm⟩)
  exact ⟨(Finset.eq_of_subset_of_card_le hzt (by simpa using h₃)).symm,
    (Finset.eq_of_subset_of_card_le hzb (by have := w.triple; omega)).symm⟩

lemma Figure.meet (h : Figure O E A) (w : Glow O E Q Z)
    (hc : GapCircuit (E ∩ O) C) : A ⊆ C ∨ CommonRow Z A C := by
  refine or_iff_not_imp_left.mpr (h.sole w (w.distinguished hc) ?_)
  have hm := h.mark w
  have hu := w.gap (Finset.union_subset h.sub hc.sub) ⟨Z,Finset.mem_union_left _ hm⟩
  rw [verts_union] at hu
  have := Finset.card_union_add_card_inter A C
  have := Finset.card_union_add_card_inter (verts A) (verts C)
  have := h.size
  have := hc.low
  omega

lemma Figure.span (h : Figure O E A) (b : Figure O E B) (w : Glow O E Q Z)
    (hne : A ≠ B) : CommonRow Z A B ∨ GapCircuit (E ∩ O) (A ∪ B) := by
  by_cases ht : (verts A ∩ verts B).card ≤ (A ∩ B).card + 2
  · exact Or.inl (h.sole w (b.mark w) ht (fun hs => hne (b.no_nesting h hs)))
  have hl : (verts (A ∪ B)).card ≤ (A ∪ B).card + 1 := by
    rw [verts_union]
    have := Finset.card_union_add_card_inter A B
    have := Finset.card_union_add_card_inter (verts A) (verts B)
    have := h.size
    have := b.size
    omega
  obtain ⟨C,hc⟩ := extract_circuit (show ¬Sparse (A ∪ B) from fun hs => by
    have := hs _ (Finset.Subset.refl _) ⟨Z,Finset.mem_union_left _ (h.mark w)⟩;omega)
  have hc' := hc.mono (Finset.union_subset h.sub b.sub)
  have ha : A ⊆ C := by
    rcases h.meet w hc' with hs|hs
    · exact hs
    apply False.elim (b.no_circuit w hc' ?_)
    intro e he
    rcases Finset.mem_union.mp (hc.sub he) with he'|he'
    · have := (Finset.mem_singleton.mp (hs.1 ▸ (Finset.mem_inter.mpr ⟨he',he⟩ : e ∈ A ∩ C)))
      exact this.symm ▸ b.mark w
    exact he'
  have hb : B ⊆ C := by
    rcases b.meet w hc' with hs|hs
    · exact hs
    apply False.elim (h.no_circuit w hc' ?_)
    intro e he
    rcases Finset.mem_union.mp (hc.sub he) with he'|he'
    · exact he'
    have := (Finset.mem_singleton.mp (hs.1 ▸ (Finset.mem_inter.mpr ⟨he',he⟩ : e ∈ B ∩ C)))
    exact this.symm ▸ h.mark w
  exact Finset.Subset.antisymm hc.sub (Finset.union_subset ha hb) ▸ Or.inr hc'

lemma Glow.figure (h : Glow O E Q Z) : ∃ A, Figure O E A := by
  by_contra hn
  have hf : F7Free (E ∩ O) := f7_iff.mpr fun φ hi hs =>
    hn ⟨_,Or.inl ⟨φ,hi,rfl⟩,hs⟩
  have hq : Q8Free (E ∩ O) := q8_iff.mpr fun φ hi hs =>
    hn ⟨_,Or.inr ⟨φ,hi,rfl⟩,hs⟩
  obtain ⟨C,hc⟩ := h.ribbon hf hq
  exact hc.impossible

end Liu757

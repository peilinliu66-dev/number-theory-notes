module

public import OPL.HenningYeo.Basic
public import OPL.Liu757.Q8
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Cover number and the piece reduction
Definitions and arguments follow Peilin Liu, *Five ninths*, §§1–2,
and the proof of Theorem 1 of the supplementary note. The notation for
the vertex union and for hitting a family is that of Open Problems Lab.
A ground set is not implicit in the cover number: isolated vertices
may be retained in a separate finite set throughout every operation.
-/

namespace Liu757

open OpenProblemsLab.HY

abbrev Family (α : Type*) := Finset (Finset α)

variable {α : Type*} [DecidableEq α] {E F G : Family α} {T U : Finset α} {x : α}

def Clean (E : Family α) : Prop := ∀ e ∈ E, e.Nonempty

structure InQ (E : Family α) : Prop where
  l3 : IsL3 E
  f7 : F7Free E
  q8 : Q8Free E
  gap : ∀ F ⊆ E, F.Nonempty → F.card + 2 ≤ (verts F).card

theorem InQ.mono (h : InQ E) (hF : F ⊆ E) : InQ F where
  l3 := h.l3.mono hF
  f7 := h.f7.mono hF
  q8 := fun g hg ⟨a,b,c,d,e,f⟩ => h.q8 g hg ⟨hF a,hF b,hF c,hF d,hF e,hF f⟩
  gap := fun _ hG => h.gap _ (hG.trans hF)

theorem InQ.clean (h : InQ E) : Clean E := by
  intro e he
  exact Finset.card_pos.mp (by rw [h.l3.card3 e he]; decide)

theorem Clean.mono (h : Clean E) (hF : F ⊆ E) : Clean F :=
  fun _ he => h _ (hF he)

theorem Clean.all (h : Clean E) : IsTransversal E (verts E) := by
  intro e he
  obtain ⟨x,hx⟩ := h _ he
  exact ⟨x,Finset.mem_inter.mpr ⟨hx,subset_verts he hx⟩⟩

noncomputable def τ (E : Family α) : ℕ :=
  sInf {n : ℕ | ∃ T : Finset α, IsTransversal E T ∧ T.card = n}

def Minimum (E : Family α) (T : Finset α) : Prop :=
  IsTransversal E T ∧ T.card = τ E

def Available (E : Family α) (x : α) : Prop :=
  ∃ T, Minimum E T ∧ x ∈ T

def Compatible (E : Family α) (x y : α) : Prop :=
  ∃ T, Minimum E T ∧ x ∈ T ∧ y ∈ T

def PairCompatible (E : Family α) : Prop :=
  ∀ x ∈ verts E, ∀ y ∈ verts E, Compatible E x y

theorem tau_le (h : IsTransversal E T) : τ E ≤ T.card :=
  Nat.sInf_le (s := {n : ℕ | ∃ T : Finset α, IsTransversal E T ∧ T.card = n}) ⟨T,h,rfl⟩

theorem Clean.opt (h : Clean E) : ∃ T, Minimum E T := by
  have hp : {n : ℕ | ∃ T : Finset α, IsTransversal E T ∧ T.card = n}.Nonempty :=
    ⟨_,verts E,h.all,rfl⟩
  exact Nat.sInf_mem hp

theorem Minimum.sub (h : Minimum E T) : T ⊆ verts E := by
  have h₁ := tau_le h.1.inter_verts
  have heq : T ∩ verts E = T :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (h.2 ▸ h₁)
  exact heq ▸ (show T ∩ verts E ⊆ verts E from Finset.inter_subset_right)

theorem Clean.tau_mono (h : Clean E) (hF : F ⊆ E) : τ F ≤ τ E := by
  obtain ⟨T,hT⟩ := h.opt
  exact (tau_le (hT.1.mono hF)).trans_eq hT.2

@[simp] theorem tau_empty : τ (∅ : Family α) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact tau_le (T := ∅) (by intro e h; simp at h)

theorem tau_union_le (hE : Clean E) (hF : Clean F) : τ (E ∪ F) ≤ τ E + τ F := by
  obtain ⟨T,hT⟩ := hE.opt
  obtain ⟨U,hU⟩ := hF.opt
  exact (tau_le (hT.1.union hU.1)).trans ((Finset.card_union_le T U).trans_eq
    (congrArg₂ (· + ·) hT.2 hU.2))

theorem tau_add (hE : Clean E) (hF : Clean F) (hd : Disjoint (verts E) (verts F)) :
    τ (E ∪ F) = τ E + τ F := by
  apply (tau_union_le hE hF).antisymm
  have hc : Clean (E ∪ F) := by
    intro e he
    rcases Finset.mem_union.mp he with he|he
    · exact hE _ he
    · exact hF _ he
  obtain ⟨T,hT⟩ := hc.opt
  have ha := tau_le (hT.1.mono Finset.subset_union_left).inter_verts
  have hb := tau_le (hT.1.mono Finset.subset_union_right).inter_verts
  have hdis : Disjoint (T ∩ verts E) (T ∩ verts F) :=
    hd.mono Finset.inter_subset_right Finset.inter_subset_right
  have hu : (T ∩ verts E) ∪ (T ∩ verts F) ⊆ T :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have ht := Finset.card_le_card hu
  rw [Finset.card_union_of_disjoint hdis, hT.2] at ht
  exact (Nat.add_le_add ha hb).trans ht

theorem tau_del_le (h : Clean E) (U : Finset α) : τ E ≤ τ (del E U) + U.card := by
  obtain ⟨T,hT⟩ := (h.mono (del_subset E U)).opt
  exact (tau_le hT.1.of_del).trans ((Finset.card_union_le T U).trans_eq (by rw [hT.2]))

theorem tau_ins (he : T.Nonempty) (hE : Clean E) : τ (insert T E) ≤ τ E + 1 := by
  obtain ⟨x,hx⟩ := he
  obtain ⟨U,hU⟩ := hE.opt
  have hi : IsTransversal (insert T E) (insert x U) := by
    intro e he'
    rcases Finset.mem_insert.mp he' with rfl|h
    · exact ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_insert_self ..⟩⟩
    · obtain ⟨y,hy⟩ := hU.1 e h
      exact ⟨y,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
        Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).2⟩⟩
  exact (tau_le hi).trans ((Finset.card_insert_le x U).trans_eq (by rw [hU.2]))

def Critical (E : Family α) : Prop := ∀ e ∈ E, τ (E.erase e) < τ E

/-- Connectedness of the incidence graph expressed by the cut it forbids. -/
def Joined (E : Family α) : Prop :=
  ∀ F ⊆ E, F.Nonempty → (E \ F).Nonempty → ¬ Disjoint (verts F) (verts (E \ F))

structure Piece (E : Family α) : Prop where
  ne : E.Nonempty
  clean : Clean E
  crit : Critical E
  joined : Joined E

theorem Critical.save (h : Critical E) (hE : Clean E) {e : Finset α} (he : e ∈ E) :
    τ (E.erase e) + 1 = τ E := by
  have hu := tau_ins (hE _ he) (hE.mono (Finset.erase_subset e E))
  rw [Finset.insert_erase he] at hu
  exact (Nat.succ_le_of_lt (h e he)).antisymm hu

theorem Critical.saving (h : Critical E) (hE : Clean E) {e : Finset α} (he : e ∈ E) :
    ∃ T, Minimum (E.erase e) T ∧ T.card + 1 = τ E ∧ Disjoint T e := by
  obtain ⟨T,hT⟩ := (hE.mono (Finset.erase_subset e E)).opt
  refine ⟨T,hT,hT.2 ▸ h.save hE he,?_⟩
  by_contra hn
  obtain ⟨x,hx,hxe⟩ := Finset.not_disjoint_iff.mp hn
  have hcov : IsTransversal E T := by
    intro f hf
    by_cases hfe : f = e
    · subst f; exact ⟨x,Finset.mem_inter.mpr ⟨hxe,hx⟩⟩
    · exact hT.1 f (Finset.mem_erase.mpr ⟨hfe,hf⟩)
  exact (h e he).not_ge ((tau_le hcov).trans_eq hT.2)

theorem Critical.available (h : Critical E) (hE : Clean E) (hx : x ∈ verts E) :
    Available E x := by
  obtain ⟨e,he,hxe⟩ := mem_verts.mp hx
  obtain ⟨T,hT,hc,hd⟩ := h.saving hE he
  have hcov : IsTransversal E (insert x T) := by
    intro f hf
    by_cases hfe : f = e
    · subst f; exact ⟨x,Finset.mem_inter.mpr ⟨hxe,Finset.mem_insert_self ..⟩⟩
    · obtain ⟨y,hy⟩ := hT.1 f (Finset.mem_erase.mpr ⟨hfe,hf⟩)
      exact ⟨y,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
        Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).2⟩⟩
  exact ⟨insert x T,⟨hcov, (Finset.card_insert_of_notMem
    (fun hxt => Finset.disjoint_left.mp hd hxt hxe)).trans hc⟩,Finset.mem_insert_self ..⟩

theorem Available.drop (h : Available E x) (hE : Clean E) :
    τ (del E {x}) + 1 = τ E := by
  obtain ⟨T,hT,hx⟩ := h
  have hr : IsTransversal (del E {x}) (T.erase x) := by
    intro f hf
    obtain ⟨y,hy⟩ := hT.1 f (mem_del.mp hf).1
    obtain ⟨hyf,hyt⟩ := Finset.mem_inter.mp hy
    have hne : y ≠ x := fun eq => Finset.disjoint_left.mp (mem_del.mp hf).2 hyf
      (Finset.mem_singleton.mpr eq)
    exact ⟨y,Finset.mem_inter.mpr ⟨hyf,Finset.mem_erase.mpr ⟨hne,hyt⟩⟩⟩
  have hh := tau_le hr
  have hl := tau_del_le hE {x}
  rw [Finset.card_singleton] at hl
  exact (Nat.add_le_add_right hh 1).trans_eq
    ((Finset.card_erase_add_one hx).trans hT.2) |>.antisymm hl

end Liu757

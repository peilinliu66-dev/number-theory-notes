module

public import OPL.Liu757.Reduction

@[expose] public section

/-!
# The three scored blocks
Peilin Liu, *Five ninths*, Table (2). Positions 1–8 have the labels
of the source; the numeral 0 in 'Fin 9' represents label 9. The proof
checks explicit witnesses for the cost-three state with any one
interior point prescribed. This suffices even if the extra *edge*
meets the interior more than once.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {E B : Family α} {I : Finset α}

def Inc (E : Family α) (I : Finset α) := E.filter (fun e => ¬ Disjoint e I)

lemma mem_inc {e : Finset α} : e ∈ Inc E I ↔ e ∈ E ∧ ¬ Disjoint e I := Finset.mem_filter

lemma inc_card_add_del (E : Family α) (I : Finset α) :
    (Inc E I).card + (del E I).card = E.card := by
  rw [Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not (fun e => Disjoint e I)

structure Removable (E B : Family α) (I : Finset α) : Prop where
  used : I ⊆ verts E
  seven : I.card = 7
  six : B.card = 6
  contact : B ⊆ Inc E I
  prescribe : ∀ x ∈ I, ∃ T : Finset α, x ∈ T ∧ T.card ≤ 3 ∧ IsTransversal B T

theorem Removable.cheap (h : Removable E B I) (h7 : (Inc E I).card ≤ 7) : Cheap E := by
  have hi := h.seven
  have hb := h.six
  have hh := h.contact
  have hc := Finset.card_le_card hh
  have hk := inc_card_add_del E I
  have hne : I.Nonempty := Finset.card_pos.mp (by omega)
  have ⟨x,hx,hex⟩ : ∃ x ∈ I, ∀ f ∈ Inc E I \ B, x ∈ f := by
    rcases (Inc E I \ B).eq_empty_or_nonempty with ho|⟨e,he⟩
    · obtain ⟨x,hx⟩ := hne
      exact ⟨x,hx,by simp [ho]⟩
    · have hun : (Inc E I \ B).card ≤ 1 := by
        have := Finset.card_sdiff_add_card_eq_card hh
        omega
      obtain ⟨x,hxe,hx⟩ := Finset.not_disjoint_iff.mp (mem_inc.mp (Finset.mem_sdiff.mp he).1).2
      exact ⟨x,hx,fun f hf => (Finset.card_le_one_iff.mp hun he hf) ▸ hxe⟩
  obtain ⟨T,hxt,ht,hbT⟩ := h.prescribe x hx
  refine ⟨I,T,h.used,hne,?_,by omega⟩
  intro e he hd
  by_cases heb : e ∈ B
  · exact hbT e heb
  · exact ⟨x, Finset.mem_inter.mpr
      ⟨hex e (Finset.mem_sdiff.mpr ⟨mem_inc.mpr ⟨he,hd⟩,heb⟩),hxt⟩⟩

namespace Block

def interior : Finset (Fin 9) := {3,4,5,6,7,8,0}

def base : Fin 3 → Family (Fin 9)
  | 0 => {{1,3,4},{2,3,5},{3,6,7},{4,6,8},{4,7,0},{5,8,0}}
  | 1 => {{1,3,4},{2,3,5},{3,6,7},{4,6,8},{5,6,0},{7,8,0}}
  | 2 => {{1,8,3},{2,8,4},{8,5,6},{8,7,0},{3,5,7},{4,6,0}}

def witnesses : Fin 3 → Family (Fin 9)
  | 0 => {{3,4,5},{3,6,0},{3,7,8}}
  | 1 => {{3,4,0},{3,5,8},{3,6,7}}
  | 2 => {{3,4,8},{5,6,8},{7,8,0}}

set_option maxRecDepth 3000
set_option maxHeartbeats 2500000

theorem seven : interior.card = 7 := by decide +kernel
theorem six : ∀ t, (base t).card = 6 := by decide +kernel
theorem used : ∀ t, interior ⊆ verts (base t) := by decide +kernel
theorem contact : ∀ t, ∀ e ∈ base t, ¬ Disjoint e interior := by decide +kernel
theorem prescribe : ∀ t, ∀ x ∈ interior, ∃ T ∈ witnesses t,
    x ∈ T ∧ T ⊆ interior ∧ T.card = 3 ∧ ∀ e ∈ base t, (e ∩ T).Nonempty := by
  decide +kernel

def edges (g : Fin 9 → α) (t : Fin 3) : Family α :=
  (base t).image (Finset.image g)

def inside (g : Fin 9 → α) : Finset α := interior.image g

theorem removable {g : Fin 9 → α} {t : Fin 3}
    (hg : Function.Injective g) (hb : edges g t ⊆ E) :
    Removable E (edges g t) (inside g) where
  used := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨e,he,hie⟩ := mem_verts.mp (used t hi)
    exact mem_verts.mpr ⟨_,hb (Finset.mem_image_of_mem (Finset.image g) he),
      Finset.mem_image_of_mem g hie⟩
  seven := (Finset.card_image_of_injective _ hg).trans seven
  six := (Finset.card_image_of_injective _ (Finset.image_injective hg)).trans (six t)
  contact := by
    intro e he
    refine mem_inc.mpr ⟨hb he,?_⟩
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨i,hi,hI⟩ := Finset.not_disjoint_iff.mp (contact t f hf)
    exact Finset.not_disjoint_iff.mpr ⟨g i,Finset.mem_image_of_mem g hi,
      Finset.mem_image_of_mem g hI⟩
  prescribe := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨T,_,hit,_,ht,hs⟩ := prescribe t i hi
    refine ⟨T.image g,Finset.mem_image_of_mem g hit,
      ((Finset.card_image_of_injective _ hg).trans ht).le,?_⟩
    intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a,ha⟩ := hs f hf
    obtain ⟨haf,hat⟩ := Finset.mem_inter.mp ha
    exact ⟨g a,Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem g haf,
      Finset.mem_image_of_mem g hat⟩⟩

end Block

def Bare (E : Family α) : Prop :=
  ∀ t : Fin 3, ∀ g : Fin 9 → α, Function.Injective g → Block.edges g t ⊆ E →
    8 ≤ (Inc E (Block.inside g)).card

theorem bare_of_notCheap (h : ¬ Cheap E) : Bare E := by
  intro t g hg he
  by_contra hn
  exact h ((Block.removable hg he).cheap (by omega))

/-- A sufficient fragment of Proposition 4: in the unmarked, triple-only
setting and in the absence of a scored block it suffices to prove P ≤ 2. -/
def BareGoal (α : Type*) [DecidableEq α] : Prop :=
  ∀ E : Family α, InQ E → Piece E → Bare E → PTwo E

theorem pieceGoal_of_bareGoal (h : BareGoal α) : PieceGoal α :=
  fun E hc hp hn => h E hc hp (bare_of_notCheap hn)

end Liu757

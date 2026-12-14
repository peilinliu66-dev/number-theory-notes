module

public import OPL.Liu757.Score

@[expose] public section

/-!
# The exact induction target
Peilin Liu, Proposition 4. In the notation below P is pot, L is L,
and e is excess. All auxiliary implications are local to pieces.
No proposition below is added to the axiom set.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E B F G A : Family α} {I J K : Finset α}
  {x y z : α}

def Ask (E : Family α) (U : Finset α) : Prop := ∃ T, Minimum E T ∧ U ⊆ T

lemma Ask.mono (h : Ask E I) (hs : J ⊆ I) : Ask E J := by
  obtain ⟨T,hT,hi⟩ := h
  exact ⟨T,hT,hs.trans hi⟩

lemma ask_pair : Ask E {x,y} ↔ Compatible E x y := by
  simp [Ask,Compatible,Finset.insert_subset_iff]

lemma Compatible.symm (h : Compatible E x y) : Compatible E y x := by
  obtain ⟨T,hT,hx,hy⟩ := h
  exact ⟨T,hT,hy,hx⟩

lemma Available.same (h : Available E x) : Compatible E x x := by
  obtain ⟨T,hT,hx⟩ := h
  exact ⟨T,hT,hx,hx⟩

def Intact (O E : Family α) (I : Finset α) : Prop := Fits O E I ∧ credit E I = 2
def Defect (O E : Family α) (I : Finset α) : Prop := Fits O E I ∧ credit E I = 1
def Scored (O E : Family α) (I : Finset α) : Prop := Fits O E I ∧ 0 < credit E I

lemma Intact.scored (h : Intact O E I) : Scored O E I := ⟨h.1,by rw [h.2]; decide⟩
lemma Defect.scored (h : Defect O E I) : Scored O E I := ⟨h.1,by rw [h.2]; decide⟩

lemma Scored.cases (h : Scored O E I) : Intact O E I ∨ Defect O E I := by
  obtain ⟨hf,hc⟩ := h
  have := hf.max_credit
  by_cases h : credit E I = 2
  · exact .inl ⟨hf,h⟩
  · exact .inr ⟨hf,by omega⟩

lemma chosen_scored (hi : I ∈ layout O E) : Scored O E I :=
  ⟨(chosen O E).1.fits _ hi,(chosen O E).2.1 _ hi⟩

lemma Scored.live (h : Scored O E I) : 0 < L O E := h.2.trans_le h.1.le

lemma live_iff : 0 < L O E ↔ ∃ I, Scored O E I := by
  constructor
  · intro h
    rcases (layout O E).eq_empty_or_nonempty with he|⟨I,hi⟩
    · simp [L,he,score] at h
    · exact ⟨I,chosen_scored hi⟩
  · rintro ⟨I,hI⟩
    exact hI.live

structure TwoRequests (O E : Family α) : Prop where
  intact : ∀ I, Intact O E I → ∀ x ∈ I, ∀ y ∈ verts E, Compatible E x y
  defective : ∀ I J, Defect O E I → Defect O E J → Disjoint I J →
    ∀ x ∈ I, ∀ y ∈ J, Compatible E x y

structure ThreeRequests (O E : Family α) : Prop where
  single : ∀ I J K, Scored O E I → Scored O E J → Scored O E K →
    Disjoint I J → Disjoint I K → Disjoint J K →
    ∀ x ∈ I, ∀ y ∈ J, ∀ z ∈ K, Ask E {x,y,z}
  double : ∀ I J, Intact O E I → Intact O E J → Disjoint I J →
    ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ J, Ask E {x,y,z}

structure TightRules (O E : Family α) : Prop where
  intact : ∀ I, Scored O E I → Intact O E I
  removal : ∀ I, Scored O E I →
    Piece (del E I) ∧ verts (del E I) = verts E \ I ∧ 1 ≤ excess O (del E I)
  extra : ∀ I J, Scored O E I → Scored O E J → Disjoint I J →
    ∀ x ∈ I, ∀ y ∈ J, ∀ z ∈ verts E, Ask E {x,y,z}
  single : ∀ I J K U, Scored O E I → Scored O E J → Scored O E K → Scored O E U →
    Disjoint I J → Disjoint I K → Disjoint I U → Disjoint J K → Disjoint J U →
    Disjoint K U → ∀ x ∈ I, ∀ y ∈ J, ∀ z ∈ K, ∀ w ∈ U, Ask E {x,y,z,w}
  double : ∀ I J K, Scored O E I → Scored O E J → Scored O E K →
    Disjoint I J → Disjoint I K → Disjoint J K →
    ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ J, ∀ w ∈ K, Ask E {x,y,z,w}

def Alternative (O E : Family α) : Prop :=
  excess O E ≤ 2 ∨ (pot O E = 2 ∧ L O E = 0 ∧ PairCompatible E)

structure Good (O E : Family α) : Prop where
  bound : Alternative O E
  two : 0 ≤ excess O E → TwoRequests O E
  three : 1 ≤ excess O E → ThreeRequests O E
  tight : excess O E = 2 → 0 < L O E → TightRules O E

theorem Good.silent (h0 : L O E = 0) (hb : Alternative O E) : Good O E := by
  have hn : ∀ I, ¬ Scored O E I := fun I h => h.live.ne' h0
  exact ⟨hb,fun _ =>
    ⟨fun I h => False.elim (hn I h.scored),fun I _ h => False.elim (hn I h.scored)⟩,
    fun _ => ⟨fun I _ _ h => False.elim (hn I h),fun I _ h => False.elim (hn I h.scored)⟩,
    fun _ h => False.elim (h.ne' h0)⟩

lemma Good.small (h : pot O E ≤ 1) (hl : L O E = 0) : Good O E := by
  exact Good.silent hl (.inl (by unfold excess; omega))

lemma Good.exception (h : pot O E = 2) (hl : L O E = 0) (hp : PairCompatible E) :
    Good O E := Good.silent hl (.inr ⟨h,hl,hp⟩)

theorem Piece.singleton_good (h : Piece E) {e : Finset α} (he : e ∈ E) (hs : e.card = 1)
    (O : Family α) : Good O E := by
  obtain ⟨heq,hp,hpc⟩ := h.singleton_fee he hs O
  refine Good.exception hp ?_ hpc
  by_contra hn
  obtain ⟨I,hI⟩ := live_iff.mp (Nat.pos_of_ne_zero hn)
  have hk := Finset.card_le_card hI.1.sub
  rw [hI.1.seven, heq] at hk
  simp [verts,hs] at hk

def PropFour (α : Type*) [DecidableEq α] : Prop :=
  ∀ O E : Family α, Admiss O E → Piece E → Good O E

theorem PropFour.bare {α : Type*} [DecidableEq α] (hp : PropFour α) : BareGoal α := by
  intro E hq he hb
  rw [hq.ptwo]
  rcases (hp E E hq.admiss he).bound with h|h
  · unfold excess at h
    rw [hb.zero] at h
    omega
  · exact h.1.le

def measure (E : Family α) : ℕ := (verts E).card + E.card

structure Challenge (O E : Family α) : Prop where
  admiss : Admiss O E
  piece : Piece E
  large : ∀ {e : Finset α}, e ∈ E → 2 ≤ e.card
  ih : ∀ G F : Family α, measure F < measure E → Admiss G F → Piece F → Good G F

theorem Challenge.big (h : Challenge O E) {e : Finset α} (he : e ∈ E) : 2 ≤ e.card := h.large he

lemma measure_lt (hs : F ⊂ E) : measure F < measure E :=
  Nat.add_lt_add_of_le_of_lt (Finset.card_le_card (verts_mono hs.1)) (Finset.card_lt_card hs)

lemma Challenge.sub (h : Challenge O E) (hs : F ⊂ E) (hp : Piece F) : Good O F :=
  h.ih O _ (measure_lt hs) (h.admiss.mono hs.1) hp

theorem Challenge.under {D : Family α} (h : Challenge O E) (hm : measure F < measure E) (ha : Admiss D F)
    (hp : Piece F) (hs : 1 < F.card) : Challenge D F :=
  ⟨ha,hp,fun {_} he => (hp.size_two he hs),fun G B hk => h.ih G B (hk.trans hm)⟩

theorem propFour_of_no_challenge (h : ∀ O E : Family α, Challenge O E → ¬ Good O E → False) :
    PropFour α := by
  intro O E
  induction hm : measure E using Nat.strong_induction_on generalizing O E with
  | _ n ih =>
    intro ha hp
    by_contra hn
    apply h O E _ hn
    refine ⟨ha,hp,?_,fun G F hlt => ih _ (hm ▸ hlt) G F rfl⟩
    intro e he
    have hne := Finset.card_pos.mpr (hp.clean e he)
    by_contra! hk
    exact hn (hp.singleton_good he (by omega) O)

end Liu757

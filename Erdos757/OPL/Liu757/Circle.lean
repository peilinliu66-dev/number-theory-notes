module

public import OPL.Liu757.Soundings

@[expose] public section

/-!
# The six-point circle of constrained terminal pairs
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


structure Circle (B : Family α) (U V W T I Z : Finset α) : Prop where
  ok : InQ B
  wide : 5 ≤ railRank B (U ∪ V ∪ W ∪ T ∪ I ∪ Z)
  t0 : U.card = 2
  t1 : V.card = 2
  t2 : W.card = 2
  t3 : T.card = 2
  t4 : I.card = 2
  t5 : Z.card = 2
  e0 : U ≠ W
  e1 : V ≠ T
  e2 : W ≠ I
  e3 : T ≠ Z
  e4 : I ≠ U
  e5 : Z ≠ V
  w0 : Wave B U V
  w1 : Wave B V W
  w2 : Wave B W T
  w3 : Wave B T I
  w4 : Wave B I Z
  w5 : Wave B Z U
  d0 : Disjoint U V
  d1 : Disjoint V W
  d2 : Disjoint W T
  d3 : Disjoint T I
  d4 : Disjoint I Z
  d5 : Disjoint Z U

structure Fair (B : Family α) (U V W T I Z : Finset α) : Prop where
  h4 : 4 ≤ railRank B (W ∪ Z)
  free2 : Disjoint W (U ∪ V ∪ T ∪ I)
  free5 : Disjoint Z (U ∪ V ∪ T ∪ I)
  j1 : 2 < railRank B (V ∪ W)
  j2 : 2 < railRank B (W ∪ T)
  j3 : 2 < railRank B (T ∪ I)
  j4 : 2 < railRank B (I ∪ Z)
  j5 : 2 < railRank B (Z ∪ U)

def FairChoice (B : Family α) (U V W T I Z : Finset α) : Prop :=
  Fair B U V W T I Z ∨
  Fair B V W T I Z U ∨
  Fair B W T I Z U V ∨
  Fair B T I Z U V W ∨
  Fair B I Z U V W T ∨
  Fair B Z U V W T I
lemma FairChoice.rot (h : FairChoice B V W T I Z U) : FairChoice B U V W T I Z := by
  unfold FairChoice at h ⊢;tauto

namespace Circle
variable (h : Circle B U V W T I Z)
include h

lemma step : Circle B V W T I Z U := by
  have hx : U ∪ V ∪ W ∪ T ∪ I ∪ Z = V ∪ W ∪ T ∪ I ∪ Z ∪ U := by ac_rfl
  exact ⟨h.ok,hx ▸ h.wide,
    h.t1,h.t2,h.t3,h.t4,h.t5,h.t0,
    h.e1,h.e2,h.e3,h.e4,h.e5,h.e0,
    h.w1,h.w2,h.w3,h.w4,h.w5,h.w0,
    h.d1,h.d2,h.d3,h.d4,h.d5,h.d0⟩

lemma expand (hs : SpanWitness B e D) (hu : U ⊆ arena e D) (hw : W ⊆ arena e D) :
    V ⊆ arena e D := h.w0.middle h.w1.rev h.ok hs hu hw h.t0 h.t2 h.t1 h.e0

lemma total (hs : SpanWitness B e D)
    (h0 : U ⊆ arena e D)
    (h1 : V ⊆ arena e D)
    (h2 : W ⊆ arena e D)
    (h3 : T ⊆ arena e D)
    (h4 : I ⊆ arena e D)
    (h5 : Z ⊆ arena e D) :
    5 ≤ railRank B e := by
  refine h.wide.trans ((rail_mono B ?_).trans hs.small)
  exact Finset.union_subset (Finset.union_subset (Finset.union_subset
    (Finset.union_subset (Finset.union_subset h0 h1) h2) h3) h4) h5

lemma triangle : 5 ≤ railRank B (U ∪ W ∪ I) := by
  obtain ⟨D,hd⟩ := rail_exists B (U ∪ W ∪ I)
  have hu : U ⊆ arena (U ∪ W ∪ I) D :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have hw : W ⊆ arena (U ∪ W ∪ I) D :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have hi : I ⊆ arena (U ∪ W ∪ I) D :=
    Finset.subset_union_right.trans Finset.subset_union_left
  exact h.total hd hu (h.expand hd hu hw) hw (h.step.step.expand hd hw hi) hi
    (h.step.step.step.step.expand hd hi hu)

lemma twin : 5 ≤ railRank B ((U ∪ T) ∪ (V ∪ I)) := by
  obtain ⟨D,hd⟩ := rail_exists B ((U ∪ T) ∪ (V ∪ I))
  let Y := arena ((U ∪ T) ∪ (V ∪ I)) D
  have hu : U ⊆ Y := (Finset.subset_union_left.trans Finset.subset_union_left).trans
    Finset.subset_union_left
  have ht : T ⊆ Y := (Finset.subset_union_right.trans Finset.subset_union_left).trans
    Finset.subset_union_left
  have hv : V ⊆ Y := (Finset.subset_union_left.trans Finset.subset_union_right).trans
    Finset.subset_union_left
  have hi : I ⊆ Y := (Finset.subset_union_right.trans Finset.subset_union_right).trans
    Finset.subset_union_left
  exact h.total hd hu hv (h.step.expand hd hv ht) ht hi (h.step.step.step.step.expand hd hi hu)

lemma near : railRank B (U ∪ V ∪ W) ≤ railRank B (U ∪ W) := by
  obtain ⟨D,hd⟩ := rail_exists B (U ∪ W)
  have hu : U ⊆ arena (U ∪ W) D := Finset.subset_union_left.trans Finset.subset_union_left
  have hw : W ⊆ arena (U ∪ W) D := Finset.subset_union_right.trans Finset.subset_union_left
  exact (rail_mono _ (Finset.union_subset
    (Finset.union_subset hu (h.expand hd hu hw)) hw)).trans hd.small

lemma four : 4 ≤ railRank B (U ∪ V ∪ W ∪ T) := by
  have hg : 5 ≤ railRank B (U ∪ V ∪ W ∪ T ∪ I) :=
    h.triangle.trans (rail_mono B (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
  have hq := rail_walk h.ok h.t3 (show T ⊆ U ∪ V ∪ W ∪ T from Finset.subset_union_right)
    (Finset.Subset.refl (U ∪ V ∪ W ∪ T ∪ I))
  have := h.w3.three
  omega

lemma separated (h1 : 2 < railRank B (U ∪ V))
    (h2 : 2 < railRank B (T ∪ I)) (hne : U ≠ T) :
    7 ≤ railRank B (U ∪ T) + railRank B (V ∪ I) := by
  have ht := h.w0.tension h.w3 h.ok h1 h2
    (show U ⊆ U ∪ T from Finset.subset_union_left)
    (show V ⊆ V ∪ I from Finset.subset_union_left)
    Finset.subset_union_right Finset.subset_union_right hne
  have := h.twin
  omega

end Circle
end Liu757

module

public import OPL.Liu757.FairChoice

@[expose] public section

/-!
# All six oriented costs before eliminating low triples
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}

lemma Crossed.swap (h : Crossed B U T I V) : Crossed B V I T U := by
  unfold Crossed at h ⊢
  rcases h with h|h|h|h|h
  · exact .inl h.rev
  · right;left;rw [show V ∪ I ∪ T ∪ U = U ∪ T ∪ I ∪ V by ac_rfl];exact h
  · right;right;right;left;rw [Finset.union_comm I T];exact h
  · right;right;left;rw [Finset.union_comm I T];exact h
  exact .inr (.inr (.inr (.inr (by rw [Finset.union_comm V U,Finset.union_comm I T];exact h))))

lemma Crossed.broad (h : Crossed B U T I V) (hq : InQ B) (hu : U.card = 2)
    (hv : V.card = 2) (hr : 5 ≤ railRank B (U ∪ T ∪ I ∪ V)) : Wave B U V := by
  rcases h with h|h|h|h|h
  · exact h
  · omega
  · have := rail_plus hq (show U ∪ T ∪ I ∪ V ⊆ (T ∪ I ∪ U) ∪ V from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
    rw [rail_pair hq hv] at this;omega
  · have := rail_plus hq (show U ∪ T ∪ I ∪ V ⊆ (T ∪ I ∪ V) ∪ U from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
    rw [rail_pair hq hu] at this;omega
  have he : U ∪ T ∪ I ∪ V = U ∪ V := by
    rw [show U ∪ T ∪ I ∪ V = (U ∪ V) ∪ (T ∪ I) by ac_rfl,← h];simp
  rw [he] at hr
  have := rail_pairwise B hu hv;omega

lemma same_two (hq : InQ B) (hu : U.card = 2)
    (h1 : railRank B (V ∪ U) ≤ 2) (h2 : railRank B (W ∪ U) ≤ 2) :
    railRank B (U ∪ V ∪ W) ≤ 2 := by
  have h3 := rail_both B (show U ∪ V ∪ W ⊆ (V ∪ U) ∪ (W ∪ U) from (by intro x hx; simp only [Finset.mem_union] at hx ⊢;tauto))
    Finset.subset_union_right Finset.subset_union_right
  rw [rail_pair hq hu] at h3
  omega

def signpost (U X : Finset α) : ℤ := if U ⊆ X then 1 else 0

structure GaugeRing (B : Family α) (U V W T I Z : Finset α) : Prop where
  ok : InQ B
  supply : ∀ X, signpost U X + signpost V X + signpost W X + signpost T X + signpost I X + signpost Z X ≤ railRank B X + 1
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
  d0 : Disjoint U V
  d1 : Disjoint V W
  d2 : Disjoint W T
  d3 : Disjoint T I
  d4 : Disjoint I Z
  d5 : Disjoint Z U
  c0 : Crossed B U T I V
  c1 : Crossed B V I Z W
  c2 : Crossed B W Z U T
  c3 : Crossed B T U V I
  c4 : Crossed B I V W Z
  c5 : Crossed B Z W T U
  k0 : U ≠ T
  k1 : V ≠ I
  k2 : W ≠ Z
  k3 : T ≠ U
  k4 : I ≠ V
  k5 : Z ≠ W

namespace GaugeRing
variable (h : GaugeRing B U V W T I Z)
include h

lemma step : GaugeRing B V W T I Z U := by
  refine ⟨h.ok,?_,
    h.t1,h.t2,h.t3,h.t4,h.t5,h.t0,
    h.e1,h.e2,h.e3,h.e4,h.e5,h.e0,
    h.d1,h.d2,h.d3,h.d4,h.d5,h.d0,
    h.c1,h.c2,h.c3,h.c4,h.c5,h.c0,
    h.k1,h.k2,h.k3,h.k4,h.k5,h.k0⟩
  intro X;have := h.supply X;omega

lemma back : GaugeRing B U Z I T W V := by
  refine ⟨h.ok,?_,
    h.t0,h.t5,h.t4,h.t3,h.t2,h.t1,
    h.e4.symm,h.e3.symm,h.e2.symm,h.e1.symm,h.e0.symm,h.e5.symm,
    h.d5.symm,h.d4.symm,h.d3.symm,h.d2.symm,h.d1.symm,h.d0.symm,
    h.c5.swap,h.c4.swap,h.c3.swap,h.c2.swap,h.c1.swap,h.c0.swap,
    h.k0,h.k5,h.k4,h.k3,h.k2,h.k1⟩
  intro X;have := h.supply X;omega

lemma full (ha : U ⊆ e) (hb : V ⊆ e) (hc : W ⊆ e) (hd : T ⊆ e)
    (he : I ⊆ e) (hf : Z ⊆ e) : 5 ≤ railRank B e := by
  have := h.supply e
  simp only [signpost,ha,hb,hc,hd,he,hf,ite_true] at this;omega

lemma wide : 5 ≤ railRank B (U ∪ V ∪ W ∪ T ∪ I ∪ Z) := by
  apply h.full <;> intro i hi <;> simp only [Finset.mem_union] <;> tauto

lemma face (ha : U ⊆ e) (hb : T ⊆ e) (hc : I ⊆ e)
    (hd : W ⊆ e ∨ Z ⊆ e) : 3 ≤ railRank B e := by
  have hm := h.supply e
  rcases hd with hd|hd <;> simp only [signpost,ha,hb,hc,hd,ite_true] at hm <;>
    split_ifs at hm <;> omega

end GaugeRing
end Liu757

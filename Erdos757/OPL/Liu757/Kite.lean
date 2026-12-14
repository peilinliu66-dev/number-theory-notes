module

public import OPL.Liu757.Medway

@[expose] public section

/-!
# Two transverse partitions determine all six actual pairs
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


def Kite (U V W T I Z : Finset α) : Prop :=
  ∃ a b c d e : α, U = {a,b} ∧ V = {d,c} ∧ W = {e,b} ∧ T = {a,c} ∧
    I = {d,b} ∧ Z = {e,c}

def NoKite (U V W T I Z : Finset α) : Prop :=
  ¬ Kite U V W T I Z ∧
  ¬ Kite V W T I Z U ∧
  ¬ Kite W T I Z U V ∧
  ¬ Kite T I Z U V W ∧
  ¬ Kite I Z U V W T ∧
  ¬ Kite Z U V W T I

lemma NoKite.step (h : NoKite U V W T I Z) : NoKite V W T I Z U := by
  unfold NoKite at h ⊢;tauto

lemma different_pair (hu : U.card = 2) (hv : V.card = 2) (hne : U ≠ V) :
    ∃ v ∈ U, v ∉ V :=
  Finset.not_subset.mp fun hs => hne (Finset.eq_of_subset_of_card_le hs (hv.trans hu.symm).le)

lemma actual_pair (hu : U.card = 2) (hx : x ∈ U) (hy : y ∈ U) (hn : x ≠ y) :
    U = {x,y} := by
  symm
  exact Finset.eq_of_subset_of_card_le (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
    (by rw [hu];simp [hn])

namespace GaugeRing
variable (h : GaugeRing B U V W T I Z)
include h

lemma kite (ha : U ∪ V = T ∪ I) (hb : V ∪ W = I ∪ Z) : Kite U V W T I Z := by
  obtain ⟨a,au,ai⟩ := different_pair h.t0 h.t4 h.e4.symm
  obtain ⟨b,bi,bv⟩ := different_pair h.t4 h.t1 h.k4
  obtain ⟨c,cv,ci⟩ := different_pair h.t1 h.t4 h.k1
  obtain ⟨d,dv,dt⟩ := different_pair h.t1 h.t3 h.e1
  obtain ⟨e,ew,ei⟩ := different_pair h.t2 h.t4 h.e2
  have at' : a ∈ T := (Finset.mem_union.mp (show a ∈ T ∪ I by
    rw [← ha];exact Finset.mem_union_left _ au)).resolve_right ai
  have bu : b ∈ U := (Finset.mem_union.mp (show b ∈ U ∪ V by
    rw [ha];exact Finset.mem_union_right _ bi)).resolve_right bv
  have bw : b ∈ W := (Finset.mem_union.mp (show b ∈ V ∪ W by
    rw [hb];exact Finset.mem_union_left _ bi)).resolve_left bv
  have ct : c ∈ T := (Finset.mem_union.mp (show c ∈ T ∪ I by
    rw [← ha];exact Finset.mem_union_right _ cv)).resolve_right ci
  have cz : c ∈ Z := (Finset.mem_union.mp (show c ∈ I ∪ Z by
    rw [← hb];exact Finset.mem_union_left _ cv)).resolve_left ci
  have di : d ∈ I := (Finset.mem_union.mp (show d ∈ T ∪ I by
    rw [← ha];exact Finset.mem_union_right _ dv)).resolve_left dt
  have ez : e ∈ Z := (Finset.mem_union.mp (show e ∈ I ∪ Z by
    rw [← hb];exact Finset.mem_union_right _ ew)).resolve_left ei
  exact ⟨a,b,c,d,e,
    actual_pair h.t0 au bu (fun hh => ai (hh.symm ▸ bi)),
    actual_pair h.t1 dv cv (fun hh => dt (hh.symm ▸ ct)),
    actual_pair h.t2 ew bw (fun hh => ei (hh.symm ▸ bi)),
    actual_pair h.t3 at' ct (fun hh => Finset.disjoint_left.mp h.d0 au (hh.symm ▸ cv)),
    actual_pair h.t4 di bi (fun hh => bv (hh ▸ dv)),
    actual_pair h.t5 ez cz (fun hh => Finset.disjoint_left.mp h.d1 cv (hh ▸ ew))⟩

lemma open_wave (ha : NoKite U V W T I Z) : Wave B U V := by
  apply h.bill.resolve_right
  intro hh
  rcases h.cross2 hh with hs|hs
  · exact ha.1 (h.kite hh hs)
  exact ha.2.2.1 (h.step.step.kite hs hh.symm)

lemma closed (ha : NoKite U V W T I Z) : Circle B U V W T I Z :=
  ⟨h.ok,h.wide,h.t0,h.t1,h.t2,h.t3,h.t4,h.t5,h.e0,h.e1,h.e2,h.e3,h.e4,h.e5,
    h.open_wave ha,
    h.step.open_wave ha.step,
    h.step.step.open_wave ha.step.step,
    h.step.step.step.open_wave ha.step.step.step,
    h.step.step.step.step.open_wave ha.step.step.step.step,
    h.step.step.step.step.step.open_wave ha.step.step.step.step.step,
    h.d0,h.d1,h.d2,h.d3,h.d4,h.d5⟩

lemma decision (ha : NoKite U V W T I Z) : FairChoice B U V W T I Z := (h.closed ha).choose

end GaugeRing
end Liu757

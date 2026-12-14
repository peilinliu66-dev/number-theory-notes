module

public import OPL.Liu757.SimplePrice

@[expose] public section

/-!
# Switching from an extra row to a selected end row
We use the graph on actual rows, not a graph with abstract vertices for
coincident exterior terminals. Only the end row selected by the prescription
is used in each block. Its endpoint may belong to another interior.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


structure Switch (α : Type*) where
  b : Frame α
  src : Finset α
  leg : Finset α
  tip : α
  pt : α
  set : Finset α

variable {a : Frame α} {u v i : α} {c : Finset α → Switch α} {p : Finset α → α}


structure Wired (O E : Family α) (I : Finset α) (i : α) (s : Switch α) : Prop where
  live : s.b.On O E
  key : s.b.int = I
  item : i ∈ I
  wing : s.leg ∈ s.b.rows
  tip_end : s.tip ∈ s.b.ext
  tip_leg : s.tip ∈ s.leg
  fault : credit E I = 1 → s.b.Extra E s.src s.pt
  take : credit E I = 1 → s.set.card = 3 ∧ i ∈ s.set ∧ s.pt ∈ s.set ∧
    IsTransversal s.b.rows (insert s.tip s.set)

structure Circuit (O E A : Family α) (c : Finset α → Switch α) (p : Finset α → α) : Prop where
  flock : Flock O E A
  wire : ∀ I ∈ A, Wired O E I (p I) (c I)

lemma Scored.choose (h : Scored O E I) (hi : i ∈ I) :
    ∃ s : Switch α, Wired O E I i s := by
  obtain ⟨b,hb,rfl⟩ := h.1.frame
  by_cases hd : credit E b.int = 1
  · obtain ⟨e,x,he⟩ := hb.defect hd
    obtain ⟨u,hu,T,_,hc,hc',hi',hx'⟩ := b.prescribed_pair hi he.inside
    obtain ⟨f,hf,huf⟩ := mem_verts.mp (b.vext hu)
    exact ⟨⟨b,e,f,u,x,T⟩,hb,rfl,hi,hf,hu,huf,fun _ => he,fun _ => ⟨hc,hi',hx',hc'⟩⟩
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < b.ext.card by rw [b.two];decide)
  obtain ⟨f,hf,huf⟩ := mem_verts.mp (b.vext hu)
  exact ⟨⟨b,f,f,u,i,∅⟩,hb,rfl,hi,hf,hu,huf,fun h => False.elim (hd h),fun h => False.elim (hd h)⟩

lemma Flock.circuit (h : Flock O E A) (hne : A.Nonempty) (hp : ∀ I ∈ A, p I ∈ I) :
    ∃ c, Circuit O E A c p := by
  classical
  obtain ⟨I,hi⟩ := hne
  obtain ⟨s,_⟩ := (h.scored hi).choose (hp I hi)
  have hv (J : Finset α) : ∃ v : Switch α, J ∈ A → Wired O E J (p J) v := by
    by_cases hj : J ∈ A
    · obtain ⟨v,hv⟩ := (h.scored hj).choose (hp _ hj)
      exact ⟨v,fun _ => hv⟩
    exact ⟨s,fun h => False.elim (hj h)⟩
  choose c hc using hv
  exact ⟨c,h,hc⟩

variable {s : Switch α}

lemma Wired.out (h : Wired O E I i s) : s.tip ∉ I :=
  h.key ▸ Finset.disjoint_left.mp s.b.disj h.tip_end

lemma Wired.leg_out (h : Wired O E I i s) : s.leg \ I = {s.tip} := by
  have hs : {s.tip} ⊆ s.leg \ I :=
    Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨h.tip_leg,h.out⟩)
  refine (Finset.eq_of_subset_of_card_le hs ?_).symm
  have hu := Finset.card_sdiff_add_card_inter s.leg I
  have hd := s.b.weight h.wing
  rw [h.key] at hd
  rw [s.b.row_size h.wing] at hu
  rw [Finset.card_singleton]
  omega

lemma Wired.leg_int (h : Wired O E I i s) : (s.leg ∩ I).card = 2 := by
  have hu := Finset.card_sdiff_add_card_inter s.leg I
  rw [h.leg_out,s.b.row_size h.wing,Finset.card_singleton] at hu
  omega

lemma Wired.contacts (h : Wired O E I i s) : s.b.rows ⊆ Inc E I :=
  h.key ▸ h.live.contacts

lemma Wired.live_leg (h : Wired O E I i s) : s.leg ∈ Inc E I := h.contacts h.wing

lemma Circuit.separate (h : Circuit O E A c p) :
    (A : Set (Finset α)).PairwiseDisjoint (fun I => (c I).b.rows) := by
  intro I hi J hj hne
  apply Frame.rows_disj
  rw [(h.wire _ hi).key,(h.wire _ hj).key]
  exact h.flock.disj hi hj hne

lemma Circuit.unlinked (h : Circuit O E A c p) (hi : I ∈ A)
    (he : e ∈ Inc E I) (hout : e ∉ (c I).b.rows) :
    credit E I = 1 ∧ (c I).src = e := by
  have hv := h.wire _ hi
  rw [←hv.key] at he
  rcases (h.flock.scored hi).cases with h₁|h₁
  · rw [hv.live.intact (by rw [hv.key];exact h₁.2)] at he
    exact False.elim (hout he)
  rw [(hv.fault h₁.2).row] at he
  exact ⟨h₁.2,((Finset.mem_insert.mp he).resolve_right hout).symm⟩

def mains (A : Family α) (c : Finset α → Switch α) : Family α :=
  A.biUnion (fun I => (c I).b.rows)

def leads (A : Family α) (c : Finset α → Switch α) : Family α :=
  A.image (fun I => (c I).leg)

def roots (E A : Family α) (c : Finset α → Switch α) : Family α :=
  Inc E (verts A) \ mains A c

lemma Circuit.main_sub (h : Circuit O E A c p) : mains A c ⊆ Inc E (verts A) :=
  Finset.biUnion_subset.mpr fun _ hi => (h.wire _ hi).contacts.trans (inc_mono E (subset_verts hi))

lemma Circuit.lead_main (h : Circuit O E A c p) : leads A c ⊆ mains A c := by
  intro e he
  obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_biUnion.mpr ⟨I,hi,(h.wire _ hi).wing⟩

lemma Circuit.lead_size (h : Circuit O E A c p) : (leads A c).card ≤ A.card :=
  Finset.card_image_le

lemma Circuit.root_size (h : Circuit O E A c p) :
    (Inc E (verts A)).card = 6 * A.card + (roots E A c).card := by
  have hb : (mains A c).card = 6 * A.card := by
    rw [mains,Finset.card_biUnion h.separate,Nat.mul_comm]
    exact Finset.sum_const_nat fun _ _ => Frame.six _
  rw [←hb,Nat.add_comm]
  exact (Finset.card_sdiff_add_card_eq_card h.main_sub).symm

end Liu757

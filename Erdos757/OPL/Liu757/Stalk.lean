module

public import OPL.Liu757.Switch

@[expose] public section

/-!
# The actual flow of a forced row
The directed graph of switches is left-unique, so distinct roots
have disjoint descendant families. Cyclic components need not be
excluded; they do not contain a root and require no demand.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a : Frame α} {u v i : α} {c : Finset α → Switch α} {p : Finset α → α}


def relay (E A : Family α) (c : Finset α → Switch α) (e f : Finset α) : Prop :=
  ∃ I ∈ A, credit E I = 1 ∧ (c I).src = e ∧ (c I).leg = f

open Relation

noncomputable def stalk (E A : Family α) (c : Finset α → Switch α)
    (e : Finset α) : Family α := by
  classical
  exact (Inc E (verts A)).filter (ReflTransGen (relay E A c) e)

noncomputable def bud (E A : Family α) (c : Finset α → Switch α)
    (e : Finset α) : Family α := (stalk E A c e).erase e

noncomputable def fruit (E A : Family α) (c : Finset α → Switch α)
    (e : Finset α) : Finset α := verts (stalk E A c e) \ verts A

lemma mem_stalk : f ∈ stalk E A c e ↔ f ∈ Inc E (verts A) ∧ ReflTransGen (relay E A c) e f := by
  classical
  exact Finset.mem_filter

lemma relay.main (hs : relay E A c e f) : f ∈ leads A c := by
  obtain ⟨I,hi,_,_,hf⟩ := hs
  exact Finset.mem_image.mpr ⟨I,hi,hf⟩

lemma Circuit.leg_inj {J : Finset α} (h : Circuit O E A c p) (hi : I ∈ A) (hj : J ∈ A)
    (hf : (c I).leg ∈ (c J).b.rows) : I = J := by
  by_contra hn
  exact Finset.disjoint_left.mp (h.separate hi hj hn) (h.wire _ hi).wing hf

lemma Circuit.prev (h : Circuit O E A c p)
    (hs : relay E A c e g) (ht : relay E A c f g) : e = f := by
  obtain ⟨I,hi,_,rfl,rfl⟩ := hs
  obtain ⟨J,hj,_,rfl,he⟩ := ht
  have heq := h.leg_inj hj hi (he ▸ (h.wire _ hi).wing)
  rw [heq]

lemma Circuit.no_prev (h : Circuit O E A c p) (he : e ∈ roots E A c)
    (hs : relay E A c f e) : False := (Finset.mem_sdiff.mp he).2 (h.lead_main hs.main)

lemma Circuit.unique (h : Circuit O E A c p)
    (he : e ∈ roots E A c) (hf : f ∈ roots E A c)
    (ha : ReflTransGen (relay E A c) e g) (hb : ReflTransGen (relay E A c) f g) : e = f := by
  induction ha with
  | refl =>
    rcases hb.cases_tail with heq|⟨_,_,hs⟩
    · exact heq
    exact False.elim (h.no_prev he hs)
  | @tail i j _ hs ih =>
    rcases hb.cases_tail with rfl|⟨k,hk,ht⟩
    · exact False.elim (h.no_prev hf hs)
    have hi := h.prev hs ht
    exact ih (hi ▸ hk)

lemma Circuit.bundles (h : Circuit O E A c p) :
    (roots E A c : Set (Finset α)).PairwiseDisjoint (stalk E A c) := by
  intro e he f hf hn
  exact Finset.disjoint_left.mpr fun g hg hg' =>
    hn (h.unique he hf (mem_stalk.mp hg).2 (mem_stalk.mp hg').2)

lemma stalk_root (he : e ∈ roots E A c) : e ∈ stalk E A c e :=
  mem_stalk.mpr ⟨(Finset.mem_sdiff.mp he).1,.refl⟩

lemma stalk_eq (he : e ∈ roots E A c) :
    insert e (bud E A c e) = stalk E A c e :=
  Finset.insert_erase (stalk_root he)

lemma stalk_size (he : e ∈ roots E A c) : (bud E A c e).card + 1 = (stalk E A c e).card :=
  Finset.card_erase_add_one (stalk_root he)

lemma Circuit.bud_step (h : Circuit O E A c p) (hf : f ∈ bud E A c e) : ∃ g ∈ stalk E A c e, relay E A c g f := by
  obtain ⟨hn,hh⟩ := Finset.mem_erase.mp hf
  obtain ⟨g,hg,hs⟩ := (mem_stalk.mp hh).2.cases_tail.resolve_left hn
  have hi : g ∈ Inc E (verts A) := by
    obtain ⟨I,hi,hc,hg',_⟩ := hs
    have hw := h.wire _ hi
    rw [←hg']
    exact inc_mono E (by rw [hw.key]; exact subset_verts hi) (hw.fault hc).inc
  exact ⟨g,mem_stalk.mpr ⟨hi,hg⟩,hs⟩

lemma Circuit.follow (h : Circuit O E A c p) (hf : f ∈ stalk E A c e)
    (hs : relay E A c f g) : g ∈ stalk E A c e :=
  mem_stalk.mpr ⟨h.main_sub (h.lead_main hs.main),.tail (mem_stalk.mp hf).2 hs⟩

lemma Circuit.start (h : Circuit O E A c p) (he : e ∈ roots E A c) :
    ∃ I ∈ A, credit E I = 1 ∧ (c I).src = e := by
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
  obtain ⟨hu,hh⟩ := mem_inc.mp he
  obtain ⟨x,hxe,hx⟩ := Finset.not_disjoint_iff.mp hh
  obtain ⟨I,hi,hx⟩ := mem_verts.mp hx
  have hm := mem_inc.mpr ⟨hu,Finset.not_disjoint_iff.mpr ⟨x,hxe,hx⟩⟩
  exact ⟨I,hi,h.unlinked hi hm (fun hs => hn (Finset.mem_biUnion.mpr ⟨I,hi,hs⟩))⟩

lemma Circuit.sprout (h : Circuit O E A c p)
    (he : e ∈ roots E A c) (hi : I ∈ A) (hc : credit E I = 1)
    (hs : (c I).src ∈ stalk E A c e) : (c I).leg ∈ bud E A c e := by
  have hleg : relay E A c (c I).src (c I).leg := ⟨I,hi,hc,rfl,rfl⟩
  exact Finset.mem_erase.mpr ⟨fun hh => h.no_prev he (hh ▸ hleg),h.follow hs hleg⟩

lemma Circuit.grow (h : Circuit O E A c p) (he : e ∈ roots E A c) :
    (bud E A c e).Nonempty := by
  obtain ⟨I,hi,hc,heq⟩ := h.start he
  exact ⟨_,h.sprout he hi hc (by rw [heq];exact stalk_root he)⟩

end Liu757

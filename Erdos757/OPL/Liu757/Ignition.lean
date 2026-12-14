module

public import OPL.Liu757.Duplication

@[expose] public section

/-!
# Simultaneous satisfaction from a transversal of the exterior demands
A switch fires when its selected row can reach an exterior hit.
A hit can be propagated through any number of blocks. No ordering of
the requests is assumed and coincident exterior terminals are allowed.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a : Frame α} {u v i : α} {c : Finset α → Switch α} {p : Finset α → α}


def lit (E A : Family α) (c : Finset α → Switch α) (T : Finset α) (e : Finset α) : Prop :=
  ∃ f, Relation.ReflTransGen (relay E A c) e f ∧ (f ∩ (T \ verts A)).Nonempty

def hot (E A : Family α) (c : Finset α → Switch α) (T I : Finset α) : Prop :=
  credit E I = 1 ∧ lit E A c T (c I).leg

noncomputable def requests (E A : Family α) (c : Finset α → Switch α) : Family α :=
  (roots E A c).image (fruit E A c)

lemma lit.root (he : e ∈ roots E A c) (ht : IsTransversal (requests E A c) T) :
    lit E A c T e := by
  obtain ⟨x,hx⟩ := ht _ (Finset.mem_image_of_mem (fruit E A c) he)
  obtain ⟨hx,hxt⟩ := Finset.mem_inter.mp hx
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨f,hf,hxf⟩ := mem_verts.mp hx
  exact ⟨f,(mem_stalk.mp hf).2,x,Finset.mem_inter.mpr ⟨hxf,Finset.mem_sdiff.mpr ⟨hxt,hn⟩⟩⟩

lemma lit.opening (hl : lit E A c T e) : (e ∩ (T \ verts A)).Nonempty ∨
    ∃ I ∈ A, hot E A c T I ∧ (c I).src = e := by
  obtain ⟨f,hf,ht⟩ := hl
  rcases hf.cases_head with rfl|⟨g,⟨I,hi,hc,hs,hg⟩,hr⟩
  · exact .inl ht
  subst g
  exact .inr ⟨I,hi,⟨hc,f,hr,ht⟩,hs⟩

structure Engage (E A : Family α) (c : Finset α → Switch α) (p : Finset α → α)
    (T I R : Finset α) : Prop where
  cap : R.card = 3
  picked : p I ∈ R
  boost : hot E A c T I → (c I).pt ∈ R
  cover : ∀ V, (hot E A c T I → (c I).tip ∈ V) → R ⊆ V → IsTransversal (c I).b.rows V

lemma Circuit.engage (h : Circuit O E A c p) (T : Finset α) :
    ∃ l : Finset α → Finset α, ∀ I ∈ A, Engage E A c p T I (l I) := by
  classical
  have hv (I : Finset α) : ∃ R : Finset α, I ∈ A → Engage E A c p T I R := by
    by_cases hi : I ∈ A
    · have hh := h.wire _ hi
      by_cases hw : hot E A c T I
      · obtain ⟨hk,hp,hb,hc⟩ := hh.take hw.1
        exact ⟨_,fun _ => ⟨hk,hp,fun _ => hb,fun _ hu hr =>
          enlarge hc (Finset.insert_subset (hu hw) hr)⟩⟩
      obtain ⟨R,_,hk,hp,hc⟩ := (c I).b.one (show p I ∈ (c I).b.int by rw [hh.key]; exact hh.item)
      exact ⟨R,fun _ => ⟨hk,hp,fun h => False.elim (hw h),fun _ _ hr => enlarge hc hr⟩⟩
    exact ⟨∅,fun h => False.elim (hi h)⟩
  exact Classical.axiomOfChoice hv

lemma Circuit.burn (h : Circuit O E A c p) {l : Finset α → Finset α}
    (hl : ∀ I ∈ A, Engage E A c p T I (l I)) (hg : lit E A c T e)
    (hw : ∀ {x}, x ∈ W → W ∈ A ∧ e ∈ (c W).b.rows) :
    (e ∩ ((A.biUnion l ∪ T) \ W)).Nonempty := by
  rcases hg.opening with ⟨x,hx⟩|⟨I,hi,hot,hsrc⟩
  · obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
    obtain ⟨ht,hv⟩ := Finset.mem_sdiff.mp hx'
    exact ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ht,
      fun h => hv (subset_verts (hw h).1 h)⟩⟩⟩
  have he := (h.wire _ hi).fault hot.1
  have hi' : (c I).pt ∈ I := by simpa only [(h.wire _ hi).key] using he.inside
  have ht := Finset.mem_union_left T
    (Finset.mem_biUnion.mpr ⟨I,hi,(hl _ hi).boost hot⟩)
  refine ⟨(c I).pt,Finset.mem_inter.mpr ⟨by rw [←hsrc];exact he.in_edge,
    Finset.mem_sdiff.mpr ⟨ht,?_⟩⟩⟩
  intro hpt
  obtain ⟨hwA,hrow⟩ := hw hpt
  have hI : I = W := by
    by_contra hne
    exact Finset.disjoint_left.mp (h.flock.disj hi hwA hne) hi' hpt
  subst W
  exact he.out (by rw [hsrc]; exact hrow)

lemma Circuit.pay (h : Circuit O E A c p) (ht : IsTransversal (requests E A c) T) :
    Pay (Inc E (verts A)) T (A.image p) (3 * A.card) := by
  obtain ⟨l,hl⟩ := h.engage T
  refine ⟨A.biUnion l,Finset.card_biUnion_le.trans_eq ?_,?_,?_⟩
  · rw [Nat.mul_comm]
    exact Finset.sum_const_nat (fun _ hi => (hl _ hi).cap)
  · intro e he
    by_cases hm : e ∈ mains A c
    · obtain ⟨I,hi,hrow⟩ := Finset.mem_biUnion.mp hm
      apply (hl _ hi).cover _ _ (Finset.subset_biUnion_of_mem l hi |>.trans Finset.subset_union_left) e hrow
      intro hhot
      obtain ⟨x,hx⟩ := h.burn hl hhot.2 (W:=I) (fun _ => ⟨hi,(h.wire _ hi).wing⟩)
      obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
      obtain ⟨ht,hout⟩ := Finset.mem_sdiff.mp hx'
      have hh := Finset.mem_sdiff.mpr ⟨hx,hout⟩
      rw [(h.wire _ hi).leg_out] at hh
      exact (Finset.mem_singleton.mp hh) ▸ ht
    obtain ⟨x,hx⟩ := h.burn hl (lit.root (Finset.mem_sdiff.mpr ⟨he,hm⟩) ht)
      (W:=∅) (fun hz => False.elim (Finset.notMem_empty _ hz))
    simpa using show (e ∩ ((A.biUnion l ∪ T) \ ∅)).Nonempty from ⟨x,hx⟩
  · intro x hx
    obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨I,hi,(hl _ hi).picked⟩)

end Liu757

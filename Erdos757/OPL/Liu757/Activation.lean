module

public import OPL.Liu757.Duo

@[expose] public section

/-!
# Activating rows and reusing a payment
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


variable {a b : Frame α} {i j u v : α}

lemma Pay.finish_le (h : Pay (Inc E I) T U k) (ht : IsTransversal (del E I) T)
    (hk : T.card + k ≤ τ E) : Ask E U := by
  obtain ⟨R,hr,hc,hs⟩ := h
  have hh := join_covers (enlarge ht (Finset.subset_union_right (s₁:=R))) hc
  rw [combine] at hh
  refine ⟨_,optimal hh ?_,hs⟩
  exact (Finset.card_union_le ..).trans (by omega)

lemma Pay.stretch (h : Pay F T U k) (hr : T ⊆ V) (hk : k ≤ m) :
    Pay F V U m := by
  obtain ⟨R,hr',hc,hs⟩ := h
  have hw := Finset.union_subset_union (Finset.Subset.refl R) hr
  exact ⟨_,hr'.trans hk,enlarge hc hw,hs.trans hw⟩

lemma Pay.chain (h : Pay F T U k) (h' : Pay G (U ∪ T) V m) :
    Pay (F ∪ G) T (U ∪ V) (k + m) := by
  obtain ⟨R,hr,hc,hs⟩ := h
  obtain ⟨D,hd,hc',hs'⟩ := h'
  have h₁ : R ∪ T ⊆ R ∪ D ∪ T := Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _)
  have h₂ : D ∪ (U ∪ T) ⊆ R ∪ D ∪ T := Finset.union_subset
    (Finset.subset_union_right.trans Finset.subset_union_left)
    (Finset.union_subset (hs.trans h₁) Finset.subset_union_right)
  exact ⟨_,(Finset.card_union_le ..).trans (Nat.add_le_add hr hd),
    join_covers (enlarge hc h₁) (enlarge hc' h₂),
    Finset.union_subset (hs.trans h₁) (hs'.trans h₂)⟩

lemma Pay.buy (h : Pay F T U k) (he : e.Nonempty) : Pay (insert e F) T U (k+1) := by
  obtain ⟨z,hz⟩ := he
  obtain ⟨R,hr,hc,hs⟩ := h
  have hh : R ∪ T ⊆ insert z R ∪ T :=
    Finset.union_subset_union (Finset.subset_insert ..) (Finset.Subset.refl _)
  refine ⟨insert z R,(Finset.card_insert_le ..).trans (Nat.add_le_add_right hr _),?_,hs.trans hh⟩
  intro f hf
  rcases Finset.mem_insert.mp hf with rfl|hf
  · exact ⟨z,Finset.mem_inter.mpr ⟨hz,Finset.mem_union_left _ (Finset.mem_insert_self ..)⟩⟩
  exact enlarge hc hh _ hf

lemma Frame.pay (b : Frame α) (hi : i ∈ b.int) (T : Finset α) : Pay b.rows T {i} 3 := by
  obtain ⟨R,_,hr,hi,hc⟩ := b.one hi
  exact Pay.intro hc hr.le (Finset.singleton_subset_iff.mpr hi) T

lemma Frame.short (b : Frame α) (hi : i ∈ b.uni) (ht : b.ext ⊆ T) :
    Pay b.rows T {i} 2 := by
  obtain ⟨R,_,hr,hi,hc⟩ := b.universal_with_ends hi
  exact ⟨R,hr.le,enlarge hc (Finset.union_subset_union (Finset.Subset.refl _) ht),
    Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hi)⟩

lemma Frame.plain (b : Frame α) (ht : b.ext ⊆ T) :
    Pay b.rows T ∅ 2 := by
  obtain ⟨R,_,hr,hc⟩ := b.two_with_ends
  exact ⟨R,hr.le,enlarge hc (Finset.union_subset_union (Finset.Subset.refl _) ht),
    Finset.empty_subset _⟩

lemma Frame.Extra.hit (he : a.Extra E e x) (hi : i ∈ a.int) (ht : (e ∩ T).Nonempty) :
    Pay (Inc E a.int) T {i} 3 := by
  rw [he.row]
  exact (a.pay hi T).add_edge (ht.mono (Finset.inter_subset_inter (Finset.Subset.refl _)
    Finset.subset_union_right))

lemma Frame.Extra.easy (he : a.Extra E e x) (hi : a.Easy i x) (T : Finset α) :
    Pay (Inc E a.int) T {i} 3 := by
  obtain ⟨R,_,hr,hc,hi,hx⟩ := hi
  rw [he.row]
  apply Pay.intro _ hr.le (Finset.singleton_subset_iff.mpr hi)
  intro f hf
  rcases Finset.mem_insert.mp hf with rfl|hf
  · exact ⟨x,Finset.mem_inter.mpr ⟨he.in_edge,hx⟩⟩
  exact hc _ hf

lemma Frame.Extra.enable (he : a.Extra E e x) (hi : i ∈ a.int) :
    ∃ u ∈ a.ext, ∀ T : Finset α, (insert u e ∩ T).Nonempty → Pay (Inc E a.int) T {i} 3 := by
  obtain ⟨u,hu,R,_,hr,hc,hi',hx⟩ := a.prescribed_pair hi he.inside
  refine ⟨u,hu,fun T ht => ?_⟩
  obtain ⟨z,hz⟩ := ht
  obtain ⟨hz,hzt⟩ := Finset.mem_inter.mp hz
  rcases Finset.mem_insert.mp hz with rfl|hz
  · rw [he.row]
    refine ⟨R,hr.le,?_,Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hi')⟩
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|hf
    · exact ⟨x,Finset.mem_inter.mpr ⟨he.in_edge,Finset.mem_union_left _ hx⟩⟩
    exact enlarge hc (Finset.insert_subset (Finset.mem_union_right _ hzt)
      Finset.subset_union_left) _ hf
  exact he.hit hi ⟨z,Finset.mem_inter.mpr ⟨hz,hzt⟩⟩

lemma Pay.finish_two (h : Pay (Inc E (U ∪ V)) T ({i} ∪ {j}) (3+3))
    (ht : Minimum (del E (U ∪ V)) T) (hk : τ E = τ (del E (U ∪ V)) + 6) :
    Compatible E i j := by
  apply ask_pair.mp
  simpa only [Finset.singleton_union] using h.finish ht hk

theorem Challenge.apart (h : Challenge O E) (h0 : 0 ≤ excess O E)
    (ha : Scored O E a.int) (hb : Scored O E b.int) (hc : Apart E a b e f x y)
    (hi : i ∈ a.int) (hj : j ∈ b.int) : Compatible E i j := by
  obtain ⟨u,hu,he⟩ := hc.left.enable hi
  obtain ⟨v,hv,hf⟩ := hc.right.enable hj
  obtain ⟨T,ht,hT,hT'⟩ := can_both.mp (h.joined_ends h0 ha hb hc hu hv)
  exact ((he _ hT).adjoin (hf _ hT')).finish_two ht (h.double_drop h0 ha hb hc.disj)

end Liu757

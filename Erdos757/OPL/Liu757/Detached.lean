module

public import OPL.Liu757.Leaves

@[expose] public section

/-!
# The equality case of a joined pair of demands
An unsuccessful joint request supplies a genuine detached component of
the old exterior graph, with three or more original end positions.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


variable {a b : Frame α}

structure Detached (F B : Family α) : Prop where
  piece : Piece B
  sub : B ⊆ F
  apart : Disjoint (verts B) (verts (F \ B))

lemma Packing.detach (h : Packing P) (hm : (missingRows E U P).card = 0)
    (hb : B ∈ native E U P) : Detached (del E U) B := by
  obtain ⟨hb,hs⟩ := mem_native.mp hb
  refine ⟨h.piece _ hb,hs,Finset.disjoint_left.mpr ?_⟩
  intro x hx hx'
  obtain ⟨e,he,hxe⟩ := mem_verts.mp hx'
  obtain ⟨hf,hn⟩ := Finset.mem_sdiff.mp he
  have henn : del E U ⊆ total P := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm)
  have hk : ¬Disjoint e (verts (total {B})) := by
    rw [total_singleton]
    exact Finset.not_disjoint_iff.mpr ⟨x,hxe,hx⟩
  have hh := h.inherited (Finset.singleton_subset_iff.mpr hb) (henn hf) hk
  exact hn (by simpa using hh)

lemma Detached.ports (hb : Detached (del E U) B) :
    Liu757.ports E B ⊆ pos (Inc E U) (verts B) := by
  intro p hp
  obtain ⟨he,hx,hxe⟩ := mem_pos.mp hp
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
  exact mem_pos.mpr ⟨mem_inc.mpr ⟨he,fun hd => Finset.disjoint_left.mp hb.apart hx
    (subset_verts (Finset.mem_sdiff.mpr ⟨mem_del.mpr ⟨he,hd⟩,hn⟩) hxe)⟩,hx,hxe⟩

lemma Detached.force (hb : Detached F B) (hc : Clean F) (he : Disjoint (verts B) e)
    (hh : Can F {e}) (hx : x ∈ verts B) :
    ∃ T, Minimum F T ∧ x ∈ T ∧ (e ∩ T).Nonempty := by
  obtain ⟨R,hR,hr⟩ := hb.piece.crit.available hb.piece.clean hx
  obtain ⟨T,ht,z,hz⟩ := can_single.mp hh
  obtain ⟨hz,hzt⟩ := Finset.mem_inter.mp hz
  have hg := hc.mono (show F \ B ⊆ F from Finset.sdiff_subset)
  have ht' : IsTransversal (F \ B) (T \ verts B) := by
    intro f hf
    obtain ⟨y,hy⟩ := ht.1 f (Finset.mem_sdiff.mp hf).1
    obtain ⟨hy,hyt⟩ := Finset.mem_inter.mp hy
    exact ⟨y,Finset.mem_inter.mpr ⟨hy,Finset.mem_sdiff.mpr
      ⟨hyt,Finset.disjoint_right.mp hb.apart (subset_verts hf hy)⟩⟩⟩
  have hs : B ∪ (F \ B) = F := Finset.union_sdiff_of_subset hb.sub
  have hτ := tau_add hb.piece.clean hg hb.apart
  rw [hs] at hτ
  have h₁ := tau_le (show IsTransversal B (T ∩ verts B) by
    intro f hf
    obtain ⟨y,hy⟩ := ht.1 _ (hb.sub hf)
    obtain ⟨hy,hyT⟩ := Finset.mem_inter.mp hy
    exact ⟨y,Finset.mem_inter.mpr ⟨hy,Finset.mem_inter.mpr ⟨hyT,subset_verts hf hy⟩⟩⟩)
  have hcard := Finset.card_sdiff_add_card_inter T (verts B)
  refine ⟨R ∪ (T \ verts B),optimal ?_ ?_,Finset.mem_union_left _ hr,
    ⟨z,Finset.mem_inter.mpr ⟨hz,Finset.mem_union_right _ (Finset.mem_sdiff.mpr
      ⟨hzt,Finset.disjoint_right.mp he hz⟩)⟩⟩⟩
  · rw [←hs]
    exact join_covers (enlarge hR.1 Finset.subset_union_left)
      (enlarge ht' Finset.subset_union_right)
  · apply le_trans (Finset.card_union_le ..)
    rw [hR.2]
    rw [ht.2] at hcard
    omega

lemma Packing.pivot_away (h : Packing P) (hn : newRows E U P = pivot U e f x) :
    Disjoint (verts (total (native E U P))) e ∧ Disjoint (verts (total (native E U P))) f := by
  have hd := h.new_disj E U
  rw [hn] at hd
  refine ⟨hd.mono_right (subset_verts (Finset.mem_insert_self ..)),Finset.disjoint_left.mpr ?_⟩
  intro z hz hzf
  have hzu := Finset.disjoint_left.mp (native_disj E U P) hz
  exact Finset.disjoint_left.mp hd hz (subset_verts
    (show shift U f x ∈ pivot U e f x by simp [pivot])
    (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hzf,hzu⟩)))

lemma Amend.singleton_forced (ha : Amend O E Q M U) (h : Challenge O E) (hr : Reduces M P)
    (hs : del E U ⊂ E) (hf : (off E U P).card ≤ 4)
    (hh : (2 : ℤ) + (missingRows E U P).card ≤
      ∑ B ∈ native E U P, residual E Q U B) :
    ∃ B, native E U P = {B} ∧ Detached (del E U) B ∧ 3 ≤ (pos (Inc E U) (verts B)).card := by
  have hn : (native E U P).Nonempty := by
    by_contra! hk
    rw [hk,Finset.sum_empty] at hh
    omega
  have hp := ha.home h hr hs hn
  have hp' := Finset.card_pos.mpr hn
  obtain ⟨B,hb⟩ := Finset.card_eq_one.mp (show (native E U P).card = 1 by omega)
  have hmem : B ∈ native E U P := by rw [hb]; simp
  have hk := ha.home_one h hr hs hmem
  rw [hb,Finset.sum_singleton] at hh
  have he := (ha.home_tight h hr hs hmem (by omega)).2.2
  have hd := hr.toPacking.detach (show (missingRows E U P).card = 0 by omega) hmem
  exact ⟨_,hb,hd,he.trans (Finset.card_le_card hd.ports)⟩

lemma Amend.pivot_tight (ha : Amend O E Q M (verts A)) (h : Challenge O E)
    (h0 : 0 ≤ excess O E) (hf : Flock O E A) (htwo : A.card = 2)
    (hw : (verts M).card + (verts A).card ≤ (verts E).card + 1)
    (hr : Reduces M P) (hτ : τ (del E (verts A)) < τ M)
    (hforeign : (foreign E (verts A) P).card ≤ 1)
    (hrate : toll Q (newRows E (verts A) P) (verts A) ≤ 6 + (bonus O (Inc E (verts A)) : ℤ))
    (hi : (Inc E (verts A)).card = 14) :
    (2 : ℤ) + (missingRows E (verts A) P).card ≤
      ∑ B ∈ native E (verts A) P, residual E Q (verts A) B := by
  have hk := ha.flock hr hf h.admiss hw
  rw [←partition] at hk
  have hc := ha.abroad h hr
  omega

end Liu757

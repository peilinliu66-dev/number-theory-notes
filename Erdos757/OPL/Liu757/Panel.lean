module

public import OPL.Liu757.Nonleaves

@[expose] public section

/-!
# Saturation: reserve one actual row, and retain the assignment of every other one
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


structure Panel (O E : Family α) (P : Collection α) : Prop where
  sharp : Sharp O E
  pack : Packing P
  inside : Inside E P
  good : ∀ B ∈ P, Good O B

def rejected (E : Family α) (P : Collection α) := E \ total P

def Saturated (E : Family α) (P : Collection α) : Prop :=
  (rejected E P).card = assignments E P + 1

structure Refusal (E : Family α) (P : Collection α) (B F : Family α) : Prop where
  sub : F ⊆ rejected E P
  touch : ∀ g ∈ F, ¬Disjoint g (verts B)
  full : F.card = seats E B + 1
  fail : ¬ Can B F
  other : ∀ g ∈ rejected E P \ F, ¬Disjoint g (verts (total P) \ verts B)

lemma rejected_at (hb : B ∈ P) : rejected E P ⊆ E \ B := by
  intro g hg
  obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp hg
  exact Finset.mem_sdiff.mpr ⟨hg,fun h => hn (sub_total hb h)⟩

lemma Packing.merge_minima (hp : Packing P) {L : Family α}
    {A : Family α → Family α} (hc : ∀ B ∈ P, Can B (A B))
    (hl : ∀ e ∈ L, ∃ B ∈ P, e ∈ A B) : Can (total P) L := by
  classical
  have hx : ∀ B : Family α, ∃ T : Finset α,
      B ∈ P → Minimum B T ∧ IsTransversal (A B) T := by
    intro B
    by_cases hb : B ∈ P
    · obtain ⟨T,hT⟩ := hc B hb
      exact ⟨T,fun _ => hT⟩
    exact ⟨∅,fun h => False.elim (hb h)⟩
  obtain ⟨T,hT⟩ := Classical.axiomOfChoice hx
  have hh {B} (hb : B ∈ P) : T B ⊆ P.biUnion T := Finset.subset_biUnion_of_mem T hb
  refine ⟨P.biUnion T,optimal ?_ ?_,?_⟩
  · intro e he
    obtain ⟨B,hb,hE⟩ := mem_total.mp he
    exact enlarge (hT B hb).1.1 (hh hb) _ hE
  · rw [hp.t]
    exact Finset.card_biUnion_le.trans_eq
      (Finset.sum_congr rfl (fun B hb => (hT B hb).1.2))
  intro e he
  obtain ⟨B,hb,hE⟩ := hl e he
  exact enlarge (hT B hb).2 (hh hb) _ hE

namespace Panel

variable (h : Panel O E P)
include h

lemma cap (hb : B ∈ P) : Capacity E B (seats E B) :=
  (seats_spec (h.pack.piece _ hb) E).2.2

lemma exact_links (hs : Saturated E P) (hn : P.Nonempty) :
    links E P = rejected E P := by
  have hh := h.pack.strict h.inside h.sharp.piece hn (c:=seats E) (fun _ hb => h.cap hb)
  apply Finset.eq_of_subset_of_card_le (Finset.filter_subset ..)
  change (rejected E P).card ≤ (links E P).card
  rw [hs]
  exact hh

lemma conflict (hs : Saturated E P) (hb : B ∈ P) (he : e ∈ rejected E P) :
    ∃ A : Family α → Family α,
      (∀ g ∈ rejected E P, g ≠ e → ∃ D ∈ P, g ∈ A D) ∧
      (∀ D ∈ P, A D ⊆ E \ D ∧ (∀ g ∈ A D, ¬Disjoint g (verts D)) ∧
         (A D).card ≤ seats E D) ∧ ¬ Can B (insert e (A B)) := by
  classical
  have hn : P.Nonempty := ⟨_,hb⟩
  have hv := h.exact_links hs hn
  have ha := h.pack.reserve (c:=seats E) h.inside h.sharp.piece (fun _ hd => h.cap hd)
    (hv ▸ hs) (show e ∈ links E P from by rw [hv];exact he)
  obtain ⟨A,hl,hA⟩ := ha.split (Finset.erase_subset ..)
  refine ⟨A,fun _ hg hne => hl _ (Finset.mem_erase.mpr ⟨hne,hv.symm ▸ hg⟩),hA,?_⟩
  intro hh
  let C := fun D : Family α => if D = B then insert e (A D) else A D
  have hc : ∀ D ∈ P, Can D (C D) := by
    intro D hd
    dsimp [C]
    split
    · subst D;exact hh
    obtain ⟨h₁,h₂,h₃⟩ := hA D hd
    exact h.cap hd _ h₁ h₂ h₃
  have hh' : ∀ g ∈ links E P, ∃ D ∈ P, g ∈ C D := by
    intro g hg
    by_cases hge : g = e
    · exact ⟨B,hb,by simp [C,hge]⟩
    obtain ⟨D,hd,hd'⟩ := hl g (Finset.mem_erase.mpr ⟨hge,hg⟩)
    exact ⟨D,hd,by dsimp [C];split <;> simp [hd']⟩
  obtain ⟨T,hT,ht⟩ := h.pack.merge_minima hc hh'
  exact h.pack.no_restore h.inside h.sharp.piece hn hT.1 ht hT.2.le

lemma refusal (hs : Saturated E P) (hb : B ∈ P) (he : e ∈ rejected E P)
    (ht : ¬Disjoint e (verts B)) : ∃ F, e ∈ F ∧ Refusal E P B F := by
  obtain ⟨A,hl,hA,hn⟩ := h.conflict hs hb he
  let F := insert e (A B)
  have hf : ∀ g ∈ F, ¬Disjoint g (verts B) := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl|hh
    · exact ht
    exact (hA B hb).2.1 g hh
  have hx : F ⊆ E \ B := Finset.insert_subset (rejected_at hb he) (hA B hb).1
  have hk : F ⊆ rejected E P := by
    intro g hg
    obtain ⟨hg',hn⟩ := Finset.mem_sdiff.mp (hx hg)
    refine Finset.mem_sdiff.mpr ⟨hg',fun hm => hn ?_⟩
    simpa using h.pack.inherited (Finset.singleton_subset_iff.mpr hb) hm
      (by simpa using hf g hg)
  have hh := (Finset.card_insert_le e (A B)).trans
    (Nat.add_le_add_right (hA B hb).2.2 1)
  have hc : seats E B < F.card := lt_of_not_ge (fun hle => hn (h.cap hb F hx hf hle))
  refine ⟨F,Finset.mem_insert_self ..,hk,hf,le_antisymm hh hc,hn,?_⟩
  intro g hg
  obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp hg
  obtain ⟨D,hd,hd'⟩ := hl g hg (fun h' => hn (Finset.mem_insert.mpr (.inl h')))
  have hne : D ≠ B := by rintro rfl; exact hn (Finset.mem_insert_of_mem hd')
  obtain ⟨u,hu,hv⟩ := Finset.not_disjoint_iff.mp ((hA D hd).2.1 _ hd')
  exact Finset.not_disjoint_iff.mpr ⟨u,hu,Finset.mem_sdiff.mpr
    ⟨verts_mono (sub_total hd) hv,Finset.disjoint_left.mp (h.pack.disj hd hb hne) hv⟩⟩

end Panel

end Liu757

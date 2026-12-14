module

public import OPL.Liu757.Barge

@[expose] public section

/-!
# No nontrivial tight ordinary family can meet an intact interior
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}



lemma firstThenRest {β : Type*} [DecidableEq β] (e : β) (D : Finset β)
    (P : Finset β → Prop) (h1 : ∀ R ⊆ D, P R) (h2 : ∀ R ⊆ D, P (insert e R)) :
    ∀ R ⊆ insert e D, P R := by
  intro R hr
  by_cases h : e ∈ R
  · rw [←Finset.insert_erase h]
    exact h2 _ fun i hi => (Finset.mem_insert.mp (hr (Finset.mem_erase.mp hi).2)).resolve_left
      (Finset.mem_erase.mp hi).1
  exact h1 _ fun i hi => (Finset.mem_insert.mp (hr hi)).resolve_left (fun hh => h (hh ▸ hi))

lemma stopThenRest {β : Type*} [DecidableEq β] (e : β)
    (P : Finset β → Prop) (h1 : P ∅) (h2 : P {e}) :
    ∀ R ⊆ {e}, P R := by
  intro R hr
  rcases R.eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact h.symm ▸ h1
  have he := Finset.mem_singleton.mp (hr hx)
  have := Finset.Subset.antisymm hr (Finset.singleton_subset_iff.mpr (he ▸ hx))
  exact this.symm ▸ h2

def denseCert (R : Family (Fin 9)) :=
    (0 < R.card → R.card + 1 ≤ (verts R ∩ Block.interior).card) ∧
    (1 < R.card → R.card + 3 ≤ (verts R).card)
instance (R : Family (Fin 9)) : Decidable (denseCert R) := by unfold denseCert;infer_instance

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
lemma denseCert0 : ∀ R ⊆ Block.base 0, denseCert R := by
  rw [show Block.base 0 = ({{1,3,4},{2,3,5},{3,6,7},{4,6,8},{4,7,0},{5,8,0}} : Family (Fin 9)) by rfl]
  apply firstThenRest
  all_goals apply firstThenRest
  all_goals apply firstThenRest
  all_goals apply firstThenRest
  all_goals apply firstThenRest
  all_goals apply stopThenRest
  all_goals decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
lemma denseCert1 : ∀ R ⊆ Block.base 1, denseCert R := by
  rw [show Block.base 1 = ({{1,3,4},{2,3,5},{3,6,7},{4,6,8},{5,6,0},{7,8,0}} : Family (Fin 9)) by rfl]
  apply firstThenRest
  all_goals apply firstThenRest
  all_goals apply firstThenRest
  all_goals apply firstThenRest
  all_goals apply firstThenRest
  all_goals apply stopThenRest
  all_goals decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
lemma denseCert2 : ∀ R ⊆ Block.base 2, denseCert R := by
  rw [show Block.base 2 = ({{1,8,3},{2,8,4},{8,5,6},{8,7,0},{3,5,7},{4,6,0}} : Family (Fin 9)) by rfl]
  apply firstThenRest
  all_goals apply firstThenRest
  all_goals apply firstThenRest
  all_goals apply firstThenRest
  all_goals apply firstThenRest
  all_goals apply stopThenRest
  all_goals decide +kernel
lemma Block.denseFacts : ∀ t, ∀ R ∈ (Block.base t).powerset,
    (0 < R.card → R.card + 1 ≤ (verts R ∩ Block.interior).card) ∧
    (1 < R.card → R.card + 3 ≤ (verts R).card) := by
  intro t R hR
  have hp := Finset.mem_powerset.mp hR
  fin_cases t
  · exact denseCert0 R hp
  · exact denseCert1 R hp
  exact denseCert2 R hp

lemma Frame.denseFacts (h : B ⊆ a.rows) :
    (0 < B.card → B.card + 1 ≤ (verts B ∩ a.int).card) ∧
    (1 < B.card → B.card + 3 ≤ (verts B).card) := by
  obtain ⟨R,hR,rfl⟩ := print_pre (show B ⊆ printRows a.g (Block.base a.t) from h)
  rw [print_card a.inj,print_size a.inj,verts_print]
  have hu := Block.denseFacts a.t R (Finset.mem_powerset.mpr hR)
  refine ⟨fun hi => (hu.1 hi).trans ?_,hu.2⟩
  rw [←Finset.card_image_of_injective _ a.inj]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_inter.mp hz).1,
    Finset.mem_image_of_mem _ (Finset.mem_inter.mp hz).2⟩

lemma Intact.avoids_tight (hi : Intact O E I) (ha : Admiss O E)
    (hb : B ⊆ E ∩ O) (ht : (verts B).card ≤ B.card + 2) (hc : 2 ≤ B.card) :
    Disjoint (verts B) I := by
  obtain ⟨a,hA,rfl⟩ := hi.1.frame
  by_contra hd
  obtain ⟨x,hx,hI⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨e,he,hxe⟩ := mem_verts.mp hx
  have h' : e ∈ a.rows := by
    rw [←hA.intact hi.2]
    exact mem_inc.mpr ⟨(Finset.mem_inter.mp (hb he)).1,Finset.not_disjoint_iff.mpr ⟨_,hxe,hI⟩⟩
  have he' : e ∈ B ∩ a.rows := Finset.mem_inter.mpr ⟨he,h'⟩
  have hu := (Frame.denseFacts (a:=a) (B:=B ∩ a.rows) Finset.inter_subset_right).1
    (Finset.card_pos.mpr ⟨_,he'⟩)
  by_cases hs : B ⊆ a.rows
  · have := (Frame.denseFacts hs).2 hc; omega
  have hv : (B \ a.rows).Nonempty := Finset.sdiff_nonempty.mpr hs
  have hg := ha.ordinary.gap _ (Finset.sdiff_subset.trans hb) hv
  have hj : Disjoint (verts (B \ a.rows)) a.int := by
    refine Finset.disjoint_left.mpr fun i hh h' => ?_
    obtain ⟨g,hg,hx⟩ := mem_verts.mp hh
    obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp hg
    apply hn
    rw [←hA.intact hi.2]
    exact mem_inc.mpr ⟨(Finset.mem_inter.mp (hb hg)).1,Finset.not_disjoint_iff.mpr ⟨_,hx,h'⟩⟩
  have hk := Finset.card_le_card (Finset.union_subset
    (verts_mono (show B \ a.rows ⊆ B from Finset.sdiff_subset))
    ((show verts (B ∩ a.rows) ∩ a.int ⊆ verts (B ∩ a.rows) from Finset.inter_subset_left).trans (verts_mono Finset.inter_subset_left)))
  rw [Finset.card_union_of_disjoint (hj.mono_right Finset.inter_subset_right)] at hk
  have := Finset.card_sdiff_add_card_inter B a.rows
  omega
end Liu757

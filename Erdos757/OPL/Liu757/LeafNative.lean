module

public import OPL.Liu757.LeafSpend

@[expose] public section

/-!
# The pre-existing pieces must run at a strict loss
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a b : Frame α} {u v i l : α}


lemma extend_secondary (hc : Clean G) (hd : D ⊆ G) (ht : Minimum D T)
    (hh : ∀ g ∈ G, g ∉ D → ¬ Disjoint g (verts D) → (g ∩ T).Nonempty)
    (hu : u ∈ T) : Available G u := by
  obtain ⟨U,hs⟩ := (hc.mono (del_subset G (verts D))).opt
  have hh' := hc.tau_mono (Finset.union_subset hd (del_subset G (verts D)))
  rw [tau_add (hc.mono hd) (hc.mono (del_subset G (verts D)))
    (verts_del_disjoint G (verts D)).symm] at hh'
  refine ⟨T ∪ U,optimal ?_ ((Finset.card_union_le ..).trans (by rw [ht.2,hs.2];exact hh')),
    Finset.mem_union_left _ hu⟩
  intro g hg
  by_cases hv : Disjoint g (verts D)
  · exact enlarge hs.1 Finset.subset_union_right _ (mem_del.mpr ⟨hg,hv⟩)
  by_cases hm : g ∈ D
  · exact enlarge ht.1 Finset.subset_union_left g hm
  exact (hh _ hg hm hv).mono (Finset.inter_subset_inter (Finset.Subset.refl _)
    Finset.subset_union_left)

lemma Frame.outer_at (hg : g ∈ a.rows) (hu : u ∈ g) (hn : u ∉ a.int) :
    g \ a.int = {u} := by
  have hh := Finset.card_sdiff_add_card_inter g a.int
  have := a.row_size hg
  have := a.weight hg
  exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
    (Finset.mem_sdiff.mpr ⟨hu,hn⟩)) (by rw [Finset.card_singleton];omega)).symm

namespace Leaf

variable (h : Leaf O E a e f x y z)
include h

lemma cannot_pay (hr : Reduces (brush E a e f x y z) P)
    (heq : native E a.int P = {D}) (ho : off E a.int P = a.rows \ a.mid)
    (hc : Capacity E D ((missingRows E a.int P).card+1)) : False := by
  have hd : D ∈ native E a.int P := heq.symm ▸ Finset.mem_singleton_self _
  have ht : total (native E a.int P) = D := by simp [heq]
  have hd' := (mem_native.mp hd).2
  have hv := (verts_del_disjoint E a.int).mono_left (verts_mono hd')
  obtain ⟨u,hu,hb⟩ := h.blocked
  have hu' := Finset.disjoint_left.mp a.disj hu
  obtain ⟨k,hk,huk⟩ := mem_verts.mp (a.vext hu)
  have hko : k ∈ off E a.int P := ho.symm ▸ Finset.mem_sdiff.mpr
    ⟨hk,fun hm => hu' (Frame.mid_in hm huk)⟩
  have hkD : k ∉ D := fun hd => a.touch hk (mem_del.mp (hd' hd)).2
  have hkn := (mem_off.mp hko).2
  rw [ht] at hkn
  let F := Inc (missingRows E a.int P) (verts D)
  have hs : insert k F ⊆ E \ D := by
    apply Finset.insert_subset (Finset.mem_sdiff.mpr ⟨h.ha.sub hk,hkD⟩)
    intro g hg
    obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp (mem_inc.mp hg).1
    exact Finset.mem_sdiff.mpr ⟨(mem_del.mp hg).1,
      fun h' => hn (sub_total (mem_native.mp hd).1 h')⟩
  obtain ⟨T,hT,hh⟩ := hc _ hs (fun g hg => by
    rcases Finset.mem_insert.mp hg with rfl|hf
    · exact hkn
    · exact (mem_inc.mp hf).2) ((Finset.card_insert_le ..).trans
      (Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset ..)) _))
  obtain ⟨v,hv'⟩ := hh k (Finset.mem_insert_self ..)
  obtain ⟨hvk,hvT⟩ := Finset.mem_inter.mp hv'
  have hvu : v = u := Finset.mem_singleton.mp ((Frame.outer_at hk huk hu') ▸
    Finset.mem_sdiff.mpr ⟨hvk,Finset.disjoint_left.mp hv (hT.sub hvT)⟩ : v ∈ ({u} : Finset α))
  apply hb
  refine extend_secondary (h.risk.piece.clean.mono (del_subset ..)) hd' hT ?_ (hvu ▸ hvT)
  intro g hg hn hf
  refine hh g (Finset.mem_insert_of_mem (mem_inc.mpr ⟨Finset.mem_sdiff.mpr ⟨hg,?_⟩,hf⟩))
  intro ht'
  apply hn
  rw [← ht] at hf ⊢
  exact hr.toPacking.inherited (native_filter ..) ht' hf

lemma home (hr : Reduces (brush E a e f x y z) P)
    (hn : (native E a.int P).Nonempty) :
    (∑ D ∈ native E a.int P, residual E O a.int D) < (missingRows E a.int P).card := by
  by_contra! hge
  have hi := h.amend.home h.risk.toChallenge hr h.ha.remainder hn
  have hp := h.off_size hr
  have nn := Finset.card_pos.mpr hn
  obtain ⟨D,hd⟩ := Finset.card_eq_one.mp (show (native E a.int P).card = 1 by omega)
  have heq := Finset.eq_of_subset_of_card_le (h.off_sub hr) (by rw [a.ledge_size];omega)
  have hd' : D ∈ native E a.int P := by simp [hd]
  have hs := native_inside h.ha.remainder P D hd'
  have hD := hr.piece _ (mem_native.mp hd').1
  have hgood := h.risk.toChallenge.sub hs hD
  obtain ⟨c,_,_,hc,hc'⟩ := hgood.capacity hs h.risk.piece hD
  have hv := (verts_del_disjoint E a.int).mono_left (verts_mono (mem_native.mp hd').2)
  rw [hd,Finset.sum_singleton,residual,Finset.sdiff_eq_self_of_disjoint hv,norm_side O hs.1] at hge
  have := idle_account hs.1 O
  unfold excess at hc'
  exact h.cannot_pay hr hd heq (capacity_mono hc (by omega))

end Leaf

end Liu757

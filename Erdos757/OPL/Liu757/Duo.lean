module

public import OPL.Liu757.Detached

@[expose] public section

/-!
# Simultaneously activating two distinct exterior requirements
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


variable {a b : Frame α} {u v i j : α}

lemma Flock.pair_u (I W : Finset α) : verts {I,W} = I ∪ W := by simp [verts,Finset.biUnion_insert]

lemma Challenge.hit_pair (h : Challenge O E) (h0 : 0 ≤ excess O E)
    (hi : Scored O E I) (hw : Scored O E W) (hd : Disjoint I W)
    (he : Front E (I ∪ W) e x) :
    Can (del E (I ∪ W)) {e \ (I ∪ W)} := by
  exact (Flock.pair_u I W) ▸ (h.exterior h0 (hi.pair hw hd)
    (Finset.insert_nonempty ..) (by rw [Finset.card_pair (hi.ne hd)])
    (e:=e) (x:=x) (by rw [Flock.pair_u];exact he))

lemma Challenge.pivot_component (h : Challenge O E) (h0 : 0 ≤ excess O E)
    (ha : Scored O E a.int) (hb : Scored O E b.int) (hc : Apart E a b e f x y)
    (hn : ¬Can (del E (a.int ∪ b.int)) {e \ (a.int ∪ b.int),f \ (a.int ∪ b.int)}) :
    ∃ B, Detached (del E (a.int ∪ b.int)) B ∧ Disjoint (verts B) e ∧ Disjoint (verts B) f ∧
      3 ≤ (pos (Inc E (a.int ∪ b.int)) (verts B)).card := by
  let U := a.int ∪ b.int
  have hp := h.hit_pair h0 ha hb hc.disj hc.le
  have hp' := h.hit_pair h0 ha hb hc.disj hc.re
  have hneq : e \ U ≠ f \ U := by
    intro hEq
    apply hn
    change Can (del E U) {e \ U,f \ U}
    rw [hEq,Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
    exact hp'
  have hf := ha.pair hb hc.disj
  have hu : U ⊆ verts E := Finset.union_subset ha.1.sub hb.1.sub
  have ht : 3 ≤ (Inc E U).card := by change 3 ≤ (Inc E (a.int ∪ b.int)).card; rw [hc.fourteen]; decide
  obtain ⟨ha',hw⟩ := pivot_patch h hu ht hc.le hc.re hneq
  obtain ⟨P,hr⟩ := ha'.admiss.clean.reduce
  obtain ⟨hnot,hcan⟩ := pivot_need hc.le hp hp' hn
  have hnew := hr.new_eq rfl (pivot_disj hc.le f) (hr.must_use ha'.admiss.clean hnot hcan)
  have hfor := hr.special hnew (pivot_same hc.le f)
  have hrate := pivot_cost h hc.le hc.re hneq
  rw [←hnew] at hrate
  have htau := not_can ha'.admiss.clean hnot
  have htwo : ({a.int,b.int} : Family α).card = 2 := Finset.card_pair (ha.ne hc.disj)
  have hk := @Amend.pivot_tight α _ O E {a.int,b.int} (del E U ∪ pivot U e f x) (patchLabel O E U e) P
  rw [Flock.pair_u] at hk
  have htight := hk ha' h h0 hf htwo hw hr htau hfor hrate hc.fourteen
  obtain ⟨he,hf'⟩ := hr.toPacking.pivot_away hnew
  have hlim := hc.limit (native_disj _ _ P) he hf'
  have hoff := (inc_le_pos ..).trans hlim
  have hs := pin_delete hu (ha.1.nonempty.mono Finset.subset_union_left)
  obtain ⟨B,hB,hdet,hl⟩ := ha'.singleton_forced h hr hs hoff htight
  rw [hB,total_singleton] at he hf'
  exact ⟨B,hdet,he,hf',hl⟩

lemma hit_expand (hh : (e ∩ T).Nonempty) (hs : e ⊆ f) : (f ∩ T).Nonempty :=
  hh.mono (Finset.inter_subset_inter hs (Finset.Subset.refl _))

theorem Challenge.joined_ends (h : Challenge O E) (h0 : 0 ≤ excess O E)
    (ha : Scored O E a.int) (hb : Scored O E b.int) (hc : Apart E a b e f x y)
    (hu : u ∈ a.ext) (hv : v ∈ b.ext) :
    Can (del E (a.int ∪ b.int)) {insert u e,insert v f} := by
  rw [can_both]
  by_cases hh : Can (del E (a.int ∪ b.int)) {e \ (a.int ∪ b.int),f \ (a.int ∪ b.int)}
  · obtain ⟨T,ht,he,hf⟩ := can_both.mp hh
    exact ⟨T,ht,hit_expand he (Finset.sdiff_subset.trans (Finset.subset_insert ..)),
      hit_expand hf (Finset.sdiff_subset.trans (Finset.subset_insert ..))⟩
  obtain ⟨B,hd,he,hf,hp⟩ := h.pivot_component h0 ha hb hc hh
  have hcl := h.piece.clean.mono (del_subset E (a.int ∪ b.int))
  have hB := (verts_del_disjoint ..).mono_left (verts_mono hd.sub)
  rcases hc.choose_end hB he hf hp hu hv with hA | hA
  · obtain ⟨T,ht,hu',hT⟩ := hd.force hcl (hf.mono_right Finset.sdiff_subset)
      (h.hit_pair h0 ha hb hc.disj hc.re) hA
    exact ⟨T,ht,⟨u,Finset.mem_inter.mpr ⟨Finset.mem_insert_self ..,hu'⟩⟩,
      hit_expand hT (Finset.sdiff_subset.trans (Finset.subset_insert ..))⟩
  obtain ⟨T,ht,hv',hT⟩ := hd.force hcl (he.mono_right Finset.sdiff_subset)
    (h.hit_pair h0 ha hb hc.disj hc.le) hA
  exact ⟨T,ht,hit_expand hT (Finset.sdiff_subset.trans (Finset.subset_insert ..)),
    ⟨v,Finset.mem_inter.mpr ⟨Finset.mem_insert_self ..,hv'⟩⟩⟩

end Liu757

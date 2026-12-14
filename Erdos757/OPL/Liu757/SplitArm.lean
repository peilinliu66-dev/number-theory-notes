module

public import OPL.Liu757.Branch

@[expose] public section

/-!
# The two remaining links cost a positive amount
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma Piece.drop_sub (hp : Piece E) (hs : F ⊂ E) : τ F < τ E := by
  obtain ⟨e,he,hne⟩ := Finset.ssubset_iff_of_subset hs.1 |>.mp hs
  exact lt_of_le_of_lt ((hp.clean.mono (Finset.erase_subset e E)).tau_mono
    (Finset.subset_erase.mpr ⟨hs.1,hne⟩)) (hp.crit e he)

lemma Piece.charged (hp : Piece (E ∪ N)) (hs : E ⊂ E ∪ N) : ¬ Can E N := by
  rintro ⟨T,ht,hN⟩
  have hh : IsTransversal (E ∪ N) T := fun _ he =>
    (Finset.mem_union.mp he).elim (fun h => ht.1 _ h) (fun h => hN _ h)
  exact (hp.drop_sub hs).not_ge ((tau_le hh).trans_eq ht.2)

lemma combined_min (hc : Clean E) (hb : Clean B) (hd : Disjoint (verts E) (verts B))
    (ht : Minimum E T) (hu : Minimum B U) : Minimum (E ∪ B) (T ∪ U) := by
  have hh : IsTransversal (E ∪ B) (T ∪ U) := by
    intro d he
    exact (Finset.mem_union.mp he).elim
      (fun h' => enlarge ht.1 Finset.subset_union_left _ h')
      (fun h' => enlarge hu.1 Finset.subset_union_right _ h')
  exact optimal hh (by rw [tau_add hc hb hd,←ht.2,←hu.2];exact Finset.card_union_le ..)

def paired (E C : Family α) (f g : Finset α) := backRows E C ∪ {f,g}

namespace Branch
variable (h : Branch O E Q Z C v x y e f g)
include h


lemma vd : Disjoint (verts (del C {v})) (verts (backRows E C)) :=
  (verts_del_disjoint E (verts C)).symm.mono_left (verts_mono (del_subset ..))

lemma cleanB : Clean (backRows E C) := h.piece.clean.mono (del_subset ..)

lemma xf : f ∉ del C {v} := fun hh =>
  (Finset.mem_sdiff.mp h.f0.edge).2 (del_subset _ _ hh)

lemma heavy : del C {v} ∪ backRows E C ⊂ del E {v} := by
  rw [h.hv]
  exact (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
    ⟨f, Finset.mem_union_right _ (by simp),fun hh =>
      (Finset.mem_union.mp hh).elim h.xf h.rot.efresh⟩

lemma lower : τ (del C {v}) + τ (backRows E C) < τ (del E {v}) := by
  rw [←tau_add (h.xclean h.ve).adm.clean h.cleanB h.vd]
  exact (h.calm h.vc).unit.drop_sub h.heavy

lemma pair_in : paired E C f g ⊆ del E {v} := by
  rw [h.hv,Finset.union_assoc]
  exact Finset.subset_union_right

lemma pairclean : Clean (paired E C f g) := (h.calm h.vc).unit.clean.mono h.pair_in

lemma redundant : ¬ Can (del C {v} ∪ backRows E C) {f,g} := by
  have hp := (h.calm h.vc).unit
  have hs := h.heavy
  rw [h.hv] at hp hs
  exact hp.charged hs

lemma cannot : ¬ Can (backRows E C) {f,g} := by
  rintro ⟨T,ht,hT⟩
  obtain ⟨U,hu⟩ := (h.xclean h.ve).adm.clean.opt
  exact h.redundant ⟨_, combined_min (h.xclean h.ve).adm.clean h.cleanB h.vd hu ht,
    enlarge hT Finset.subset_union_right⟩

lemma unpaid : ¬ Compatible (del C {v}) x y := by
  rintro ⟨T,ht,hx,hy⟩
  obtain ⟨U,hu⟩ := h.cleanB.opt
  exact h.redundant (can_both.mpr ⟨_, combined_min (h.xclean h.ve).adm.clean h.cleanB h.vd ht hu,
    ⟨x,Finset.mem_inter.mpr ⟨h.f0.tip,Finset.mem_union_left _ hx⟩⟩,
    ⟨y,Finset.mem_inter.mpr ⟨h.g0.tip,Finset.mem_union_left _ hy⟩⟩⟩)

lemma smallX : pot O (del C {v}) ≤ 1 := by
  by_contra! hh
  have ht := h.xgood h.ve (by omega)
  have hv := h.xsupport h.vc
  apply h.unpaid
  exact ht _ (hv ▸ Finset.mem_sdiff.mpr ⟨h.rot.vc,by simpa using h.vx.symm⟩)
    _ (hv ▸ Finset.mem_sdiff.mpr ⟨h.rot.rot.vc,by simpa using h.vy.symm⟩)

lemma value (h1 : τ (paired E C f g) ≤ τ (backRows E C) + 1) :
    τ (del E {v}) = τ (del C {v}) + τ (backRows E C) + 1 := by
  have hl := h.lower
  have hu := tau_union_le (h.xclean h.ve).adm.clean h.pairclean
  rw [paired,←Finset.union_assoc,←h.hv] at hu
  rw [paired] at h1
  omega

end Branch
end Liu757

module

public import OPL.Liu757.BlockedPair

@[expose] public section

/-!
# The two available links enforce the cost of an ordinary pair
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


def fence (C : Family α) (v : α) := insert (endsC C) (del C {v})

structure OpenArms (O E Q : Family α) (Z : Finset α) (C : Family α) (v x y : α)
    (e f g : Finset α) : Prop extends Branch O E Q Z C v x y e f g where
  left : Can (backRows E C) {f}
  right : Can (backRows E C) {g}

namespace OpenArms
variable (h : OpenArms O E Q Z C v x y e f g)
include h


lemma flip : OpenArms O E Q Z C v y x e g f := ⟨h.swap,h.right,h.left⟩

lemma miss (ht : Minimum (del C {v}) T) : x ∉ T := by
  intro hx
  obtain ⟨W,hw,hg⟩ := can_single.mp h.right
  exact h.redundant (can_both.mpr ⟨_,combined_min (h.xclean h.ve).adm.clean h.cleanB h.vd ht hw,
    ⟨x,Finset.mem_inter.mpr ⟨h.f0.tip, Finset.mem_union_left _ hx⟩⟩,
    hg.mono (Finset.inter_subset_inter (Finset.Subset.refl _) Finset.subset_union_right)⟩)

lemma fresh : endsC C ∉ del C {v} := fun hh =>
  Finset.disjoint_singleton_right.mp (mem_del.mp hh).2 h.ve

lemma fenceClean : Clean (fence C v) := by
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|hh
  · exact ⟨v,h.ve⟩
  exact (h.xclean h.ve).adm.clean i hh

lemma rises : τ (fence C v) = τ (del C {v}) + 1 := by
  have hu := tau_ins (show (endsC C).Nonempty from ⟨v,h.ve⟩) (h.xclean h.ve).adm.clean
  refine le_antisymm hu ?_
  by_contra! hn
  obtain ⟨T,ht⟩ := h.fenceClean.opt
  have hh := optimal (ht.1.mono (Finset.subset_insert _ _)) (show T.card ≤ τ (del C {v}) by
    rw [ht.2];omega)
  obtain ⟨i,hi⟩ := ht.1 _ (Finset.mem_insert_self ..)
  obtain ⟨hi,hT⟩ := Finset.mem_inter.mp hi
  rw [h.order] at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact not_del C _ (hh.sub hT)
  · exact h.miss hh hT
  exact h.flip.miss hh hT

lemma reassigned (hi : I ∈ del C {v}) :
    ∃ W : Finset α, W.card ≤ τ (del C {v}) ∧ IsTransversal ((del C {v}).erase I) W ∧ (x ∈ W ∨ y ∈ W) := by
  have hh := (h.calm h.vc).unit
  have hi' : I ∈ del E {v} := (h.xinside h.ve).1 hi
  obtain ⟨T,ht,hc,_⟩ := hh.crit.saving hh.clean hi'
  rw [h.value h.cheap] at hc
  have hu := Finset.card_sdiff_add_card_inter T (verts C)
  have hm : IsTransversal ((del C {v}).erase I) (T ∩ verts C) := by
    intro d hd
    obtain ⟨hd',hd⟩ := Finset.mem_erase.mp hd
    obtain ⟨l,hl⟩ := ht.1 _ (Finset.mem_erase.mpr ⟨hd',(h.xinside h.ve).1 hd⟩)
    obtain ⟨hl,hT⟩ := Finset.mem_inter.mp hl
    exact ⟨l,Finset.mem_inter.mpr ⟨hl,Finset.mem_inter.mpr ⟨hT,
      subset_verts (del_subset _ _ hd) hl⟩⟩⟩
  have ho : IsTransversal (paired E C f g) T := by
    intro d hd
    refine ht.1 d (Finset.mem_erase.mpr ⟨?_,h.pair_in hd⟩)
    rintro rfl
    have hc : d ∈ C := del_subset _ _ hi
    rcases Finset.mem_union.mp hd with hb|he
    · obtain ⟨z,hz⟩ := h.piece.clean _ (h.sub hc)
      exact Finset.disjoint_left.mp (mem_del.mp hb).2 hz (subset_verts hc hz)
    rcases Finset.mem_insert.mp he with rfl|he
    · exact h.xf hi
    rw [Finset.mem_singleton.mp he] at hi; exact h.flip.xf hi
  have hb := tau_le (h.swept (ho.mono Finset.subset_union_left))
  by_cases he : x ∈ T ∨ y ∈ T
  · exact ⟨_,by omega,hm,he.imp (fun h' => Finset.mem_inter.mpr ⟨h',h.rot.vc⟩)
      (fun h' => Finset.mem_inter.mpr ⟨h',h.rot.rot.vc⟩)⟩
  have hs : IsTransversal (paired E C f g) (T \ verts C) := by
    intro d hd
    obtain ⟨z,hz⟩ := ho _ hd
    obtain ⟨hz,hT⟩ := Finset.mem_inter.mp hz
    refine ⟨z,Finset.mem_inter.mpr ⟨hz,Finset.mem_sdiff.mpr ⟨hT,?_⟩⟩⟩
    intro hz'
    rcases h.edgeOnly hd hz hz' with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact he (.inl hT)
    · exact he (.inr hT)
  have := tau_le hs
  have := h.pair_more
  exact ⟨insert x (T ∩ verts C),(Finset.card_insert_le ..).trans (by omega),
    enlarge hm (Finset.subset_insert ..),.inl (Finset.mem_insert_self ..)⟩

lemma solo (hi : I ∈ del C {v}) :
    ∃ T : Finset α, T.card ≤ τ (del C {v}) ∧ IsTransversal ((fence C v).erase I) T ∧ (x ∈ T ∨ y ∈ T) := by
  obtain ⟨T,ht,hu,hk⟩ := h.reassigned hi
  refine ⟨T,ht,?_,hk⟩
  intro d hd
  obtain ⟨hne,hd⟩ := Finset.mem_erase.mp hd
  rcases Finset.mem_insert.mp hd with rfl|hb
  · exact hk.elim (fun hh => ⟨_,Finset.mem_inter.mpr ⟨h.rot.ve,hh⟩⟩)
      (fun hh => ⟨_,Finset.mem_inter.mpr ⟨h.rot.rot.ve,hh⟩⟩)
  exact hu _ (Finset.mem_erase.mpr ⟨hne,hb⟩)

lemma not_both (hi : I ∈ del C {v}) (hx : x ∈ I) : y ∉ I := by
  intro hy
  obtain ⟨T,ht,hu,hk⟩ := h.solo hi
  have hh : IsTransversal (fence C v) T := by
    intro d hd
    by_cases hh : d = I
    · subst d
      exact hk.elim (fun ht => ⟨x,Finset.mem_inter.mpr ⟨hx,ht⟩⟩)
        (fun ht => ⟨y,Finset.mem_inter.mpr ⟨hy,ht⟩⟩)
    exact hu _ (Finset.mem_erase.mpr ⟨hh,hd⟩)
  have := tau_le hh;have := h.rises
  omega

lemma critical : Critical (fence C v) := by
  intro I hi
  rw [h.rises]
  rcases Finset.mem_insert.mp hi with rfl|hi
  · rw [fence,Finset.erase_insert h.fresh];omega
  obtain ⟨_,ht,hu,_⟩ := h.solo hi
  exact Nat.lt_succ_of_le ((tau_le hu).trans ht)

end OpenArms
end Liu757

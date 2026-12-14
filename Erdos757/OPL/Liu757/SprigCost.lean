module

public import OPL.Liu757.Sprig

@[expose] public section

/-!
# Cost, essential rows and forbidden base-edge zone of the new brush
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace Sprig
variable (h : Sprig O E Q Z a e f x y z)
include h

lemma turned : brush E a f e y x z = brush E a e f x y z := by
  rw [brush,brush,Finset.pair_comm y x,Finset.pair_comm f e]

lemma row_case (hg : g ∈ brush E a e f x y z) :
    g ∈ del E a.int ∨ g = {z,x,y} ∨ g = e ∨ g = f := by
  simpa only [brush,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] using hg

lemma boundary (hg : g ∈ brush E a e f x y z) (hv : v ∈ g) (hi : v ∈ a.int) :
    v ∈ ({z,x,y}:Finset α) := by
  rcases h.row_case hg with hd|rfl|rfl|rfl
  · exact False.elim (Finset.disjoint_left.mp (mem_del.mp hd).2 hv hi)
  · exact hv
  · have hx := Finset.mem_inter.mpr ⟨hv,hi⟩
    rw [h.front.one] at hx
    simp [Finset.mem_singleton.mp hx]
  have hy := Finset.mem_inter.mpr ⟨hv,hi⟩
  rw [h.flip.front.one] at hy
  simp [Finset.mem_singleton.mp hy]

lemma cap_leaf (hg : g ∈ brush E a e f x y z) (hz : z ∈ g) : g = {z,x,y} := by
  rcases h.row_case hg with hd|rfl|rfl|rfl
  · exact False.elim (Finset.disjoint_left.mp (mem_del.mp hd).2 hz h.toe)
  · rfl
  · exact False.elim (h.ez hz)
  exact False.elim (h.swap.ez hz)

lemma cap_arm (hg : g ∈ brush E a e f x y z) (hx : x ∈ g) : g = {z,x,y} ∨ g = e := by
  rcases h.row_case hg with hd|rfl|rfl|rfl
  · exact False.elim (Finset.disjoint_left.mp (mem_del.mp hd).2 hx h.xi)
  · exact .inl rfl
  · exact .inr rfl
  exact False.elim (h.swap.ey hx)

lemma cap_arm' (hg : g ∈ brush E a e f x y z) (hy : y ∈ g) : g = {z,x,y} ∨ g = f := by
  rw [Finset.pair_comm x y]
  exact h.swap.cap_arm (h.turned.symm ▸ hg) hy

lemma common (ht : IsTransversal (brush E a e f x y z) T)
    (hs : Minimum (del E a.int) (T \ a.int)) : x ∈ T ∩ a.int := by
  obtain ⟨u,hu⟩ := ht _ h.arm₁
  obtain ⟨he,ht⟩ := Finset.mem_inter.mp hu
  have hi : u ∈ a.int := by
    by_contra hn
    exact Finset.disjoint_left.mp (h.flip.never hs) he (Finset.mem_sdiff.mpr ⟨ht,hn⟩)
  have hk := Finset.mem_inter.mpr ⟨he,hi⟩
  rw [h.front.one] at hk
  exact Finset.mem_singleton.mp hk ▸ Finset.mem_inter.mpr ⟨ht,hi⟩

lemma tau_lower : τ (del E a.int) + 2 ≤ τ (brush E a e f x y z) := by
  obtain ⟨T,ht⟩ := h.clean.opt
  have hsh := shrink (ht.1.mono h.small)
  have hm := tau_le hsh
  obtain ⟨v,hv⟩ := ht.1 _ h.crossbar
  have hh := Finset.card_pos.mpr (show (T ∩ a.int).Nonempty from
    ⟨v,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).2,h.shelf (Finset.mem_inter.mp hv).1⟩⟩)
  have hs := Finset.card_sdiff_add_card_inter T a.int
  rw [ht.2] at hs
  by_contra! hn
  have hmin := optimal hsh (by omega)
  have hx := h.common ht.1 hmin
  have hy := h.swap.common (h.turned.symm ▸ ht.1) hmin
  have := Finset.one_lt_card.mpr ⟨x,hx,y,hy,h.xne⟩
  omega

lemma arms_cover (ht : IsTransversal (del E a.int) T) :
    IsTransversal (brush E a e f x y z) (insert x (insert y T)) := by
  intro g hg
  rcases h.row_case hg with hd|rfl|rfl|rfl
  · exact enlarge ht ((Finset.subset_insert ..).trans (Finset.subset_insert ..)) _ hd
  · exact ⟨x,by simp⟩
  · exact ⟨x,by simp [h.xe]⟩
  exact ⟨y,by simp [h.flip.xe]⟩

lemma size : τ (brush E a e f x y z) = τ (del E a.int) + 2 := by
  apply le_antisymm _ h.tau_lower
  obtain ⟨T,ht⟩ := (h.risk.piece.clean.mono (del_subset E a.int)).opt
  have hk := tau_le (h.arms_cover ht.1)
  have := Finset.card_insert_le x (insert y T)
  have := Finset.card_insert_le y T
  rw [←ht.2]
  omega

lemma keep (hr : Reduces (brush E a e f x y z) P) : e ∈ total P := by
  by_contra hn
  obtain ⟨T,ht⟩ := (h.risk.piece.clean.mono (del_subset E a.int)).opt
  have hc : IsTransversal (total P) (insert y T) := by
    intro g hg
    rcases h.row_case (hr.sub hg) with hd|rfl|rfl|rfl
    · exact enlarge ht.1 (Finset.subset_insert ..) _ hd
    · exact ⟨y,by simp⟩
    · exact False.elim (hn hg)
    exact ⟨y,by simp [h.flip.xe]⟩
  have hk := (tau_le hc).trans (Finset.card_insert_le ..)
  rw [ht.2,hr.same,h.size] at hk
  omega

lemma keeps (hr : Reduces (brush E a e f x y z) P) : {e,f} ⊆ total P :=
  Finset.insert_subset (h.keep hr) (Finset.singleton_subset_iff.mpr
    (h.swap.keep (h.turned.symm ▸ hr)))

lemma forbid_bar (hb : b.On O D) (hs : D ⊆ brush E a e f x y z) :
    {z,x,y} ∉ b.rows := by
  have hle : deg b.rows z ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro g hg k hk
    obtain ⟨hg,hz⟩ := Finset.mem_filter.mp hg
    obtain ⟨hk,hz'⟩ := Finset.mem_filter.mp hk
    exact (h.cap_leaf (hs (hb.sub hg)) hz).trans (h.cap_leaf (hs (hb.sub hk)) hz').symm
  have hz : z ∉ b.int := fun h' => by have := b.high h';omega
  intro hc
  obtain ⟨v,hv,hd⟩ := b.tall hc (fun h' => hz (h' (Finset.mem_insert_self ..)))
  have hv' : deg b.rows v ≤ 2 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact hle.trans (by decide)
    · apply le_trans _ (Finset.card_pair h.beam).le
      apply Finset.card_le_card
      intro g hg
      obtain ⟨hg,hx⟩ := Finset.mem_filter.mp hg
      exact Finset.mem_insert.mpr ((h.cap_arm (hs (hb.sub hg)) hx).imp_right Finset.mem_singleton.mpr)
    apply le_trans _ (Finset.card_pair h.beam').le
    apply Finset.card_le_card
    intro g hg
    obtain ⟨hg,hy⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_insert.mpr ((h.cap_arm' (hs (hb.sub hg)) hy).imp_right Finset.mem_singleton.mpr)
  omega

lemma avoid (hb : b.On O D) (hs : D ⊆ brush E a e f x y z) : Disjoint b.int a.int := by
  apply Finset.disjoint_left.mpr
  intro v hv hu
  have hd := b.high hv
  apply hd.not_gt
  have hn := h.forbid_bar hb hs
  change (b.rows.filter (v ∈ ·)).card < 2
  have hsub := hb.sub.trans hs
  have hh : ∀ g ∈ b.rows, v ∈ g → g = e ∨ g = f := by
    intro g hg hv
    rcases h.row_case (hsub hg) with hd|rfl|h'|h'
    · exact False.elim (Finset.disjoint_left.mp (mem_del.mp hd).2 hv hu)
    · exact False.elim (hn hg)
    · exact .inl h'
    exact .inr h'
  apply Nat.lt_succ_of_le
  apply Finset.card_le_one.mpr
  intro g hg k hk
  obtain ⟨hg,hg'⟩ := Finset.mem_filter.mp hg
  obtain ⟨hk,hk'⟩ := Finset.mem_filter.mp hk
  have hne : v ∈ e → v ∈ f → False := fun he hf =>
    h.xne ((Finset.mem_singleton.mp (h.front.one ▸ (show v ∈ e ∩ a.int from
      Finset.mem_inter.mpr ⟨he,hu⟩))).symm.trans (Finset.mem_singleton.mp
        (h.flip.front.one ▸ (show v ∈ f ∩ a.int from Finset.mem_inter.mpr ⟨hf,hu⟩))))
  rcases hh _ hg hg' with rfl|rfl <;> rcases hh _ hk hk' with rfl|rfl
  · rfl
  · exact False.elim (hne hg' hk')
  · exact False.elim (hne hk' hg')
  rfl

end Sprig

end Liu757


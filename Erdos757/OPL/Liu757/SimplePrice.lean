module

public import OPL.Liu757.Solo

@[expose] public section

/-!
# Pressure price of a simple demand, including the two real end slots
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


variable {a : Frame α} {u : α}

lemma projected_positions (K : Family α) (V : Finset α) :
    (verts K ∩ V).card ≤ (pos K V).card := by
  have h : verts K ∩ V ⊆ (pos K V).image Prod.snd := by
    intro z hz
    obtain ⟨hz,hv⟩ := Finset.mem_inter.mp hz
    obtain ⟨e,he,hze⟩ := mem_verts.mp hz
    exact Finset.mem_image.mpr ⟨(e,z),mem_pos.mpr ⟨he,hv,hze⟩,rfl⟩
  exact (Finset.card_le_card h).trans Finset.card_image_le

lemma insert_count (hn : e ∉ E) (V : Finset α) :
    (pos (insert e E) V).card = (e ∩ V).card + (pos E V).card := by
  rw [pos_left,pos_left, Finset.sum_insert hn]

lemma Solo.meet (hs : Solo O E K a e f x u) (h : Piece E)
    (hne : (del E a.int \ K.erase f).Nonempty) :
    3 ≤ (door E K a f).card + (a.ext ∩ verts K).card := by
  have hu := Finset.mem_inter.mpr ⟨hs.tip,hs.inK⟩
  have hc := Finset.card_pos.mpr (show (a.ext ∩ verts K).Nonempty from ⟨u,hu⟩)
  by_cases hsub : a.ext ∩ verts K ⊆ {u}
  · have ht := hs.door_pressure h hsub
    omega
  have ht : 1 < (a.ext ∩ verts K).card := by
    by_contra! hle
    exact hsub fun z hz => Finset.mem_singleton.mpr (Finset.card_le_one.mp hle z hz u hu)
  have he : a.ext ∩ verts K = a.ext :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [a.two];omega)
  have hi : a.ext ⊆ verts K := by rw [←he]; exact Finset.inter_subset_right
  let F := Inc E a.int ∪ K.erase f
  have hsF : F ⊆ E := Finset.union_subset (by rw [←inc_del];exact Finset.sdiff_subset)
    (hs.old.trans (del_subset ..))
  have hm := h.joined F hsF
    ⟨e,Finset.mem_union_left _ (by rw [hs.extra.row]; exact Finset.mem_insert_self ..)⟩
  dsimp only [F] at hm
  rw [peel_back] at hm
  obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp (hm hne)
  have hz0 : z ∉ a.int := by
    obtain ⟨r,hr,hzr⟩ := mem_verts.mp hz'
    exact Finset.disjoint_left.mp (mem_del.mp (Finset.mem_sdiff.mp hr).1).2 hzr
  have hzK : z ∈ verts K := by
    obtain ⟨r,hr,hzr⟩ := mem_verts.mp hz
    rcases Finset.mem_union.mp hr with hr | hr
    · rw [hs.extra.row] at hr
      rcases Finset.mem_insert.mp hr with rfl|hr
      · have hne : z ≠ x := fun he => hz0 (he ▸ hs.extra.inside)
        exact subset_verts hs.mem (hs.contain (Finset.mem_erase.mpr ⟨hne,hzr⟩))
      exact hi ((Finset.mem_union.mp (Frame.labels hr hzr)).resolve_left hz0)
    exact subset_verts (Finset.mem_erase.mp hr).2 hzr
  have hd := Finset.card_pos.mpr (show (door E K a f).Nonempty from
    ⟨z,Finset.mem_inter.mpr ⟨hzK,hz'⟩⟩)
  omega

lemma Solo.paid (hs : Solo O E K a e f x u) (h : Piece E)
    (hne : (del E a.int \ K.erase f).Nonempty) :
    (pos K (verts K)).card + 2 ≤ (pos E (verts K)).card := by
  let V := verts K
  have ho := pos_diff (del_subset E a.int) V
  rw [inc_del,hs.extra.row,insert_count hs.extra.out] at ho
  have hr := pos_diff hs.old V
  have hd : (door E K a f).card ≤ (pos (del E a.int \ K.erase f) V).card := by
    unfold door
    rw [Finset.inter_comm]
    exact projected_positions _ _
  have ht := hs.meet h hne
  change 3 ≤ (door E K a f).card + (a.ext ∩ V).card at ht
  have hb := (Finset.card_le_card (Finset.inter_subset_inter (show a.ext ⊆ verts a.rows from fun _ hz => a.vext hz)
    (Finset.Subset.refl V))).trans (projected_positions _ _)
  have hj : f.card ≤ (e ∩ V).card + 1 := by
    have hb : e.erase x ⊆ e ∩ V := fun _ hz =>
      Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hz).2,subset_verts hs.mem (hs.contain hz)⟩
    rw [hs.demand]
    exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_le_card hb) 1)
  have hf := insert_count (Finset.notMem_erase f K) V
  rw [Finset.insert_erase hs.mem, Finset.inter_eq_left.mpr (subset_verts hs.mem)] at hf
  change (pos K V).card + 2 ≤ (pos E V).card
  omega

lemma Solo.residual (hs : Solo O E K a e f x u) (h : Challenge O E)
    (hne : (del E a.int \ K.erase f).Nonempty) (ha : Amend O E Q M U)
    (hm : K ⊆ M) (hd : Disjoint (verts K) U) :
    Liu757.residual E Q U K ≤ 2 := by
  have htr := ha.transfer hm
  have hg := ha.good h hm hs.piece
  have hw := layout_change (chosen Q K).1 htr.support htr.degrees
  have hf := hs.paid h.piece hne
  unfold Liu757.residual norm
  rw [Finset.sdiff_eq_self_of_disjoint hd] at hw ⊢
  rcases hg.bound with h' | ⟨hp,_,_⟩
  · unfold excess L at h'
    omega
  omega

end Liu757

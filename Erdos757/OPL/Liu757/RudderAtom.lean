module

public import OPL.Liu757.SoundFlag

@[expose] public section

/-!
# Using a marked row with the actual three vacant names
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


lemma small_mint (h : Challenge O E) (hm : Admiss Q D) (hd : Piece D)
    (hc : measure D + 5 < measure E) (he : e ∈ D) (hr : e ∉ Q)
    (hl : IsL3 (D ∩ insert e Q)) (hx : x ∉ verts D) (hy : y ∉ verts D) (hz : z ∉ verts D)
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) (hp : pot Q D = 2) (hl0 : L Q D = 0) :
    (verts D).card = 7 ∧ D.card = 5 := by
  have h3 := hl.card3 e (Finset.mem_inter.mpr ⟨he,Finset.mem_insert_self ..⟩)
  obtain ⟨c,u,v,hcu,hcv,huv,rfl⟩ := Finset.card_eq_three.mp h3
  have hh {g : Finset α} (hg : g ∈ D ∩ Q) (hi : c ∈ g) (j : α) (hij : c ≠ j)
      (hj : j ∈ ({c,u,v} : Finset α)) : j ∉ g := by
    intro hjg
    have hs := linear_eq hl
      (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hg).1,Finset.mem_insert_of_mem (Finset.mem_inter.mp hg).2⟩)
      (Finset.mem_inter.mpr ⟨he,Finset.mem_insert_self ..⟩) hi
      (Finset.mem_insert_self ..) hjg hj hij
    exact hr (hs ▸ (Finset.mem_inter.mp hg).2)
  have ht : Mint Q D c u v x y z :=
    ⟨hm,hd,he,hr,hcu,hcv,huv,hx,hy,hz,hxy,hzx,hzy,
    fun _ hg hi => hh hg hi u hcu (by simp),fun _ hg hi => hh hg hi v hcv (by simp)⟩
  have hg := h.ih _ _ (by
    obtain ⟨h1,h2⟩ := ht.size
    unfold measure at *
    omega) ht.admiss ht.piece
  have h0 := ht.atom hl0 hp hg
  exact ⟨h0.1,h0.2.1⟩

lemma small_debit (hs : D ⊆ M) (had : Admiss Q D) (hpc : PairCompatible D)
    (h2 : ∀ {e}, e ∈ D → 2 ≤ e.card) (hp : pot Q D = 2)
    (hn : (verts D).card = 7) (he : D.card = 5)
    (ht : T ⊆ verts D) (h4 : T.card = 4) (ho : Disjoint T (verts A))
    (h3 : ∀ i ∈ T, 3 ≤ deg M i + deg G i) :
    debit Q M G A D ≤ 6 := by
  have hh : 12 ≤ (pos M T).card + (pos G T).card := by
    rw [pos_right,pos_right,←Finset.sum_add_distrib]
    exact (show 12 = ∑ _ ∈ T, 3 by simp [h4]).le.trans (Finset.sum_le_sum h3)
  have h6 : 6 ≤ (pos D (verts D \ T)).card := by
    rw [pos_right]
    have hb : (verts D \ T).card = 3 := by rw [Finset.card_sdiff_of_subset ht,hn,h4]
    exact (show 6 = ∑ _ ∈ verts D \ T, 2 by simp [hb]).le.trans (Finset.sum_le_sum
      (fun _ hi => hpc.not_tip (Finset.mem_sdiff.mp hi).1 h2))
  have hc := had.pos_bound (verts D)
  have hc' : (pos D T).card + (pos D (verts D \ T)).card ≤ (pos D (verts D)).card := by
    rw [←Finset.card_union_of_disjoint (pos_vert_disj (show Disjoint T (verts D \ T) from Finset.disjoint_left.mpr (fun _ h h' => (Finset.mem_sdiff.mp h').2 h)) D D),←pos_vertices]
    exact Finset.card_le_card (pos_mono (Finset.Subset.refl _) (Finset.union_subset ht Finset.sdiff_subset))
  have ht' : T ⊆ verts D \ verts A := fun _ hi => Finset.mem_sdiff.mpr ⟨ht hi,Finset.disjoint_left.mp ho hi⟩
  have hh' := Finset.card_le_card (pos_mono (Finset.Subset.refl (M \ D)) ht')
  have hh'' := Finset.card_le_card (pos_mono (Finset.Subset.refl G) ht')
  have hd := pos_diff hs T
  unfold debit tally outer
  omega

end Liu757


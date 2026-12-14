module

public import OPL.Liu757.Quay

@[expose] public section

/-!
# An exceptional marked component is a copy of the seven-point obstruction
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma small_mint_full (h : Challenge O E) (hm : Admiss Q D) (hd : Piece D)
    (hc : measure D + 5 < measure E) (he : e ∈ D) (hr : e ∉ Q)
    (hl : IsL3 (D ∩ insert e Q)) (hx : x ∉ verts D) (hy : y ∉ verts D) (hz : z ∉ verts D)
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) (hp : pot Q D = 2) (hl0 : L Q D = 0) :
    (verts D).card = 7 ∧ D.card = 5 ∧ D.erase e ⊆ Q ∧ τ D = 3 := by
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
  exact h0


lemma five_sparse (hl : IsL3 D) (hd : D.card ≤ 5) : Sparse D := by
  intro F hf hn
  by_contra! hh
  have hm := Finset.card_le_card hf
  have hl' := hl.mono hf
  have hs : ∑ x ∈ verts F, deg F x ≤ ∑ _x ∈ verts F, 2 :=
    Finset.sum_le_sum (fun x hx => by have := l3_fan_bound hl' hx;omega)
  rw [l3_weight hl',Finset.sum_const,smul_eq_mul] at hs
  obtain ⟨e,he⟩ := hn
  have ht := hl'.card3 _ he
  have := Finset.card_le_card (subset_verts he)
  have hh' : F ⊆ {e} := by
    intro f hF
    have ht' := hl'.card3 _ hF
    apply Finset.mem_singleton.mpr
    exact (Finset.eq_of_subset_of_card_le (subset_verts hF) (by omega)).trans
      (Finset.eq_of_subset_of_card_le (subset_verts he) (by omega)).symm
  have := Finset.card_le_card hh'
  rw [Finset.card_singleton] at this
  omega

lemma Admiral.room (h : Admiral O E P x) (hd : D ∈ P) (hk : pot O D = 2) :
    measure D + 5 < measure E := by
  have hn : D ⊂ total P := by
    refine ⟨sub_total hd,fun hh => ?_⟩
    have := h.floor
    have := h.limits.1
    rw [Finset.Subset.antisymm (sub_total hd) hh] at hk
    omega
  have h₁ := Finset.card_lt_card hn
  have h₂ := Finset.card_sdiff_add_card_eq_card h.inside.sub
  have h₃ := Finset.card_sdiff_add_card_eq_card (verts_mono h.inside.sub)
  have h₄ := h.limits.1
  unfold rejected at h₄
  have := h.prior
  have := Finset.card_le_card (verts_mono (sub_total hd))
  unfold measure
  omega

lemma Glow.gem [Infinite α] (w : Glow O E Q Z) (h : Admiral Q E P x)
    (hd : D ∈ P) (hk : pot Q D = 2) (hl0 : L Q D = 0) (hz : Z ∈ D) :
    Figure O E D := by
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset (verts D)
  obtain ⟨b,hb⟩ := Infinite.exists_notMem_finset (insert a (verts D))
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset (insert a (insert b (verts D)))
  simp only [Finset.mem_insert,not_or] at hb hc
  have hi := (h.inside _ hd).1
  have hp := h.pack.piece _ hd
  have hm := h.room hd hk
  have hlin : IsL3 (D ∩ insert Z Q) := by
    rw [← w.turn]
    exact w.lin.mono (Finset.inter_subset_inter hi (Finset.Subset.refl _))
  obtain ⟨hn,hn',hre,ht⟩ := small_mint_full w.toChallenge (w.admiss.mono hi) hp hm
    hz w.red hlin ha hb.2 hc.2.2 (Ne.symm hb.1) hc.1 hc.2.1 hk hl0
  have hsub : D ⊆ E ∩ O := by
    intro f hf
    refine Finset.mem_inter.mpr ⟨hi hf,?_⟩
    rw [w.turn]
    exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr
      (fun hh => hre (Finset.mem_erase.mpr ⟨hh,hf⟩)))
  have hf : ¬ F7Free D := by
    intro hf
    have hq : InQ D := ⟨w.lin.mono hsub,hf,q8_iff.mpr (fun φ hφ hs =>
      q8_iff.mp w.no_q8 φ hφ (Finset.Subset.trans hs hsub)),five_sparse (w.lin.mono hsub) hn'.le⟩
    have hg := w.ih D D (by omega) hq.admiss hp
    have hzero : L D D = 0 := by
      by_contra hne
      obtain ⟨I,hI⟩ := live_iff.mp (Nat.pos_of_ne_zero hne)
      obtain ⟨b,hb,_⟩ := hI.1.frame
      have hh := Finset.card_le_card hb.sub
      rw [b.six] at hh
      omega
    have hpot : pot D D = 3 := by
      unfold pot potOn
      rw [hq.bill,ht,hn,hn']
      decide
    rcases hg.bound with hh|hh <;> unfold excess at * <;> omega
  rw [f7_iff] at hf
  push Not at hf
  obtain ⟨φ,hφ,hs⟩ := hf
  refine ⟨Or.inl ⟨φ,hφ,?_⟩,hsub⟩
  exact (Finset.eq_of_subset_of_card_le (show printRows φ f7 ⊆ D from hs)
    (by rw [print_card hφ,hn'];decide)).symm

end Liu757

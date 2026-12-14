module

public import OPL.Liu757.Margins

@[expose] public section

/-!
# At most one special piece can overrun its simple price
All repeats are charged in that very piece. This handles even the case
of a one-point demand replacing an old triple with three contacts.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a : Frame α} {u v i : α} {c : Finset α → Switch α} {p : Finset α → α}


lemma Circuit.funded (h : Circuit O E A c p) (he : e ∈ roots E A c)
    (hb : 1 < (bud E A c e).card) : (roots E A c).card + 1 ≤ A.card := by
  have hm := Finset.sum_erase_add (roots E A c) (fun g => (bud E A c g).card) he
  have hn := Finset.sum_le_sum (s:=(roots E A c).erase e)
    (fun _ hg => show 1 ≤ (bud E A c _).card from
      Finset.card_pos.mpr (h.grow (Finset.mem_erase.mp hg).2))
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at hn
  have hk := Finset.card_erase_add_one he
  have hh := h.restock
  omega

lemma Circuit.cheaper (h : Circuit O E A c p) (ht : A.card = 3)
    (he : e ∈ roots E A c) (hb : 1 < (bud E A c e).card)
    (hg : g ∈ roots E A c) (hn : g ≠ e) :
    (bud E A c g).card = 1 := by
  have hm := Finset.sum_erase_add (roots E A c) (fun g => (bud E A c g).card) he
  have hu := Finset.single_le_sum (s:=(roots E A c).erase e) (f:=fun f => (bud E A c f).card)
    (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hn,hg⟩)
  have hh := h.restock
  have hl := Finset.card_pos.mpr (h.grow hg)
  omega

lemma Harvest.one_loss (h : Harvest E A c N D) (hc : Circuit O E A c p) (hp : Piece E)
    (ht : A.card = 3) (he : e ∈ D) (hb : 1 < (bud E A c e).card) :
    deficit E A c D = losses E A c e := by
  unfold deficit
  apply Finset.sum_eq_single_of_mem e he
  intro g hg hne
  have hn := hc.cheaper ht (h.sub he) hb (h.sub hg) hne
  have hh := hc.trim hp (h.sub hg)
  omega

lemma Harvest.clear (h : Harvest E A c N D) :
    Disjoint (verts (del E (verts A) ∪ N)) (verts A) := by
  rw [verts_union]
  exact Finset.disjoint_union_left.mpr ⟨verts_del_disjoint ..,Finset.sdiff_disjoint.mono_left h.outside⟩

lemma Harvest.support (h : Harvest E A c N D) (hc : Circuit O E A c p) :
    (verts (del E (verts A) ∪ N)).card + (verts A).card ≤ (verts E).card := by
  simpa using patch_size (T:=∅) hc.flock.sub (h.outside.trans Finset.subset_union_left)

lemma Harvest.replace (h : Harvest E A c N D) (hc : Circuit O E A c p) (hp : Challenge O E)
    (ht : A.card = 3) (hn : Conflict (del E (verts A)) N) :
    ∃ Q, Amend O E Q (del E (verts A) ∪ N) (verts A) := by
  obtain ⟨g,hg⟩ := hp.piece.ne
  have hsize := hc.root_size
  have hcard := h.card
  have hw := h.support hc
  refine ⟨_,hp.admiss.patch hg (h.clean hc) (fun _ hf => h.small hc hp.admiss hf)
    hn.disj (by omega) (by omega) ?_⟩
  intro z _
  simpa only [pos_singleton] using h.dominate hc {z}

lemma single_old (hsub : K ⊆ F ∪ N) (hn : (K ∩ N).card = 1) (hf : f ∈ K) (hf' : f ∈ N) :
    K.erase f ⊆ F := by
  intro g hg
  obtain ⟨hne,hg⟩ := Finset.mem_erase.mp hg
  exact (Finset.mem_union.mp (hsub hg)).resolve_right fun hh =>
    hne (Finset.card_le_one.mp hn.le g (Finset.mem_inter.mpr ⟨hg,hh⟩) f
      (Finset.mem_inter.mpr ⟨hf,hf'⟩))

lemma Flock.another_row (h : Flock O E A) (ht : A.card = 3) (hi : I ∈ A)
    (hG : G ⊆ del E (verts A)) : (del E I \ G).Nonempty := by
  obtain ⟨J,hj⟩ := Finset.card_pos.mp (show 0 < (A.erase I).card by
    have hh := Finset.card_erase_add_one hi;omega)
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  obtain ⟨b,hb,rfl⟩ := (h.fits _ hj).frame
  have hk := b.ledge_size
  have hw := Finset.card_sdiff_add_card_eq_card b.mid_sub
  rw [b.six] at hw
  obtain ⟨g,hg⟩ := Finset.card_pos.mp (show 0 < b.mid.card by omega)
  have hg' := hb.mid_del (h.disj hj hi hne) hg
  exact ⟨g,Finset.mem_sdiff.mpr ⟨hg',fun hh => b.touch (b.mid_sub hg)
    ((mem_del.mp (hG hh)).2.mono_right (subset_verts hj))⟩⟩

lemma Harvest.simple_res (h : Harvest E A c N D) (hc : Circuit O E A c p)
    (hp : Challenge O E) (ht : A.card = 3)
    (ha : Amend O E Q (del E (verts A) ∪ N) (verts A))
    (hk : K ⊆ del E (verts A) ∪ N) (hk' : Piece K) (hs : (K ∩ N).card = 1)
    (he : e ∈ D) (hf : fruit E A c e ∈ K) (hb : (bud E A c e).card = 1) :
    residual E Q (verts A) K ≤ 2 := by
  obtain ⟨I,hi,hq,hd,hf'⟩ := hc.simple hp.piece (h.sub he) hb
  subst e
  have hw := hc.wire _ hi
  have hrest := single_old hk hs hf (h.member he)
  have hdist := h.clear.mono_left (verts_mono hk)
  have hinc : (c I).b.int ⊆ verts A := by rw [hw.key];exact subset_verts hi
  have hsolo : Solo O E K (c I).b (c I).src (fruit E A c (c I).src) (c I).pt (c I).tip := by
    refine ⟨hw.live,by rw [hw.key]; exact hq,hw.fault hq,hw.tip_end,hf',hf,hk',
      hdist.symm.mono_left hinc,?_⟩
    intro g hg
    obtain ⟨hg,hd⟩ := mem_del.mp (hrest hg)
    exact mem_del.mpr ⟨hg,hd.mono_right hinc⟩
  apply hsolo.residual hp _ ha hk hdist
  rw [hw.key]
  exact hc.flock.another_row ht hi hrest

lemma Harvest.extra_res (h : Harvest E A c N D) (hc : Circuit O E A c p)
    (hp : Challenge O E) (hn : Conflict (del E (verts A)) N)
    (ha : Amend O E Q (del E (verts A) ∪ N) (verts A))
    (hk : K ⊆ del E (verts A) ∪ N) (hk' : Piece K) (he : e ∈ D)
    (hf : fruit E A c e ∈ K) (hl : 2 < residual E Q (verts A) K) :
    residual E Q (verts A) K + losses E A c e ≤ 4 := by
  have hdist := h.clear.mono_left (verts_mono hk)
  have hx := h.surplus hc hdist he (subset_verts hf)
  have ht := ha.transfer hk
  have hv := layout_change (chosen Q K).1 ht.support ht.degrees
  have hs := Finset.card_le_card (pos_mono hk (Finset.Subset.refl (verts K)))
  have hu := pos_add_edges (verts K) (inc_disj E (verts A)).symm
  rw [combine] at hu
  rw [pos_add_edges _ (show Disjoint (del E (verts A)) N from ?_)] at hs
  · unfold residual norm at hl ⊢
    rw [Finset.sdiff_eq_self_of_disjoint hdist] at hl hv ⊢
    rcases (ha.good hp hk hk').bound with h'|⟨h',_,_⟩
    · unfold excess L at h'
      omega
    omega
  exact hn.disj.symm

end Liu757

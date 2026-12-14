module

public import OPL.Liu757.Ignition

@[expose] public section

/-!
# Choosing one root per retained demand
After reducing the outer problem, images may be repeated; one source per
surviving distinct demand is enough. Bundles are paid in the deleted
incidences, simultaneously for every test set, not just singleton tests.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a : Frame α} {u v i : α} {c : Finset α → Switch α} {p : Finset α → α}


structure Harvest (E A : Family α) (c : Finset α → Switch α) (N D : Family α) : Prop where
  sub : D ⊆ roots E A c
  image : D.image (fruit E A c) = N
  many : D.card = N.card

lemma harvest_exists (hs : N ⊆ requests E A c) : ∃ D, Harvest E A c N D := by
  induction N using Finset.induction_on with
  | empty => exact ⟨∅,Finset.empty_subset _,by simp,by simp⟩
  | @insert f N hf ih =>
    obtain ⟨D,hD⟩ := ih ((Finset.subset_insert ..).trans hs)
    obtain ⟨e,he,hr⟩ := Finset.mem_image.mp (hs (Finset.mem_insert_self ..))
    have hn : e ∉ D := by
      intro he
      exact hf (by rw [←hD.image,←hr];exact Finset.mem_image_of_mem _ he)
    exact ⟨insert e D,Finset.insert_subset he hD.sub,by rw [Finset.image_insert,hD.image,hr],
      by rw [Finset.card_insert_of_notMem hn,Finset.card_insert_of_notMem hf,hD.many]⟩

lemma Harvest.inj (h : Harvest E A c N D) :
    Set.InjOn (fruit E A c) (D : Set (Finset α)) :=
  Finset.card_image_iff.mp (by rw [h.image,h.many])

lemma Harvest.member (h : Harvest E A c N D) (he : e ∈ D) :
    fruit E A c e ∈ N := by
  rw [←h.image]
  exact Finset.mem_image_of_mem _ he

lemma Harvest.hit (h : Harvest E A c N D) (hf : f ∈ N) :
    ∃ e ∈ D, fruit E A c e = f := Finset.mem_image.mp (h.image.symm ▸ hf)

lemma Harvest.card (h : Harvest E A c N D) : N.card ≤ (roots E A c).card := by
  rw [←h.many];exact Finset.card_le_card h.sub

lemma Harvest.outside (h : Harvest E A c N D) : verts N ⊆ verts E \ verts A := by
  intro x hx
  obtain ⟨f,hf,hxf⟩ := mem_verts.mp hx
  obtain ⟨e,_,rfl⟩ := h.hit hf
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hxf
  obtain ⟨g,hg,hxg⟩ := mem_verts.mp hx
  exact Finset.mem_sdiff.mpr ⟨subset_verts (mem_inc.mp (mem_stalk.mp hg).1).1 hxg,hn⟩

lemma Harvest.small (h : Harvest E A c N D) (hc : Circuit O E A c p)
    (ha : Admiss O E) (hf : f ∈ N) : f.card ≤ 3 := by
  obtain ⟨e,he,rfl⟩ := h.hit hf
  exact (hc.fruit_size (h.sub he)).trans (ha.size _ (mem_inc.mp (Finset.mem_sdiff.mp (h.sub he)).1).1)

lemma Harvest.clean (h : Harvest E A c N D) (hc : Circuit O E A c p) : Clean N := by
  intro f hf
  obtain ⟨e,he,rfl⟩ := h.hit hf
  exact hc.fruit_pos (h.sub he)

noncomputable def deficit (E A : Family α) (c : Finset α → Switch α) (D : Family α) : ℕ :=
  ∑ e ∈ D, losses E A c e

lemma Harvest.shortage (h : Harvest E A c N D) (hc : Circuit O E A c p) (hp : Piece E) :
    (roots E A c).card + deficit E A c D ≤ A.card :=
  (Nat.add_le_add_left (Finset.sum_le_sum_of_subset h.sub) _).trans (hc.budget_loss hp)

noncomputable def claims (E A : Family α) (c : Finset α → Switch α) (D : Family α) : Family α :=
  D.biUnion (stalk E A c)

lemma claims_covered (E A : Family α) (c : Finset α → Switch α) (D : Family α) :
    claims E A c D ⊆ Inc E (verts A) :=
  Finset.biUnion_subset.mpr fun _ _ _ hf => (mem_stalk.mp hf).1

lemma Harvest.charge (h : Harvest E A c N D) (hc : Circuit O E A c p) (hp : Piece E) :
    2 * N.card + deficit E A c D ≤ (claims E A c D).card := by
  have hd : (D : Set (Finset α)).PairwiseDisjoint (stalk E A c) :=
    fun _ he _ hf hn => hc.bundles (h.sub he) (h.sub hf) hn
  rw [claims,Finset.card_biUnion hd,←h.many]
  have hs := Finset.sum_le_sum (s:=D)
    (fun e he => show 2 + losses E A c e ≤ (stalk E A c e).card by
      have hu := hc.trim hp (h.sub he)
      rw [←stalk_size (h.sub he)]
      omega)
  simpa only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_comm D.card 2,deficit] using hs

lemma Harvest.positions (h : Harvest E A c N D) (hc : Circuit O E A c p) (V : Finset α) :
    (pos N V).card + (∑ e ∈ D, ((pos (stalk E A c e) V).card - (fruit E A c e ∩ V).card))
      = (pos (claims E A c D) V).card := by
  have hd : (D : Set (Finset α)).PairwiseDisjoint (stalk E A c) :=
    fun _ he _ hf hn => hc.bundles (h.sub he) (h.sub hf) hn
  rw [pos_left,←h.image,Finset.sum_image h.inj,pos_left,claims,Finset.sum_biUnion hd,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro e he
  have hl := (Finset.card_le_card (Finset.inter_subset_inter
    (show fruit E A c e ⊆ verts (stalk E A c e) from Finset.sdiff_subset)
    (Finset.Subset.refl V))).trans (projected_positions _ _)
  rw [Nat.add_sub_of_le hl,pos_left]

lemma Harvest.dominate (h : Harvest E A c N D) (hc : Circuit O E A c p) (V : Finset α) :
    (pos N V).card ≤ (pos (Inc E (verts A)) V).card :=
  (Nat.le_add_right _ _).trans ((h.positions hc V).le.trans
    (Finset.card_le_card (pos_mono (claims_covered ..) (Finset.Subset.refl V))))

lemma Harvest.surplus (h : Harvest E A c N D) (hc : Circuit O E A c p)
    (hd : Disjoint V (verts A)) (he : e ∈ D) (hv : fruit E A c e ⊆ V) :
    (pos N V).card + losses E A c e ≤ (pos (Inc E (verts A)) V).card := by
  have hu : (pos (stalk E A c e) V).card = e.card := by
    have hx : verts (stalk E A c e) ∩ V = fruit E A c e := by
      exact Finset.Subset.antisymm (fun _ hz => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1,
        Finset.disjoint_left.mp hd (Finset.mem_inter.mp hz).2⟩) (Finset.subset_inter Finset.sdiff_subset hv)
    rw [←pos_cap,hx,hc.flow (h.sub he)]
  have hs := Finset.single_le_sum (s:=D)
    (f:=fun e => (pos (stalk E A c e) V).card - (fruit E A c e ∩ V).card)
    (fun _ _ => Nat.zero_le _) he
  rw [hu,Finset.inter_eq_left.mpr hv] at hs
  exact (Nat.add_le_add_left hs _).trans ((h.positions hc V).le.trans
    (Finset.card_le_card (pos_mono (claims_covered ..) (Finset.Subset.refl V))))

end Liu757

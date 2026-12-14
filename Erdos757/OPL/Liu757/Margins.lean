module

public import OPL.Liu757.Harvest

@[expose] public section

/-!
# Old and new margins
Only the two end rows per block and the roots can reach the exterior.
Subtract all the rows in all the disjoint bundles before summing the
remaining native link charge.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a : Frame α} {u v i : α} {c : Finset α → Switch α} {p : Finset α → α}


def ledge (A : Family α) (c : Finset α → Switch α) : Family α :=
  A.biUnion (fun I => (c I).b.rows \ (c I).b.mid)

lemma Frame.ledge_size (a : Frame α) : (a.rows \ a.mid).card = 2 := by
  have hh := Finset.card_sdiff_add_card_eq_card a.mid_sub
  have hk := Finset.card_sdiff_add_card_eq_card (show Block.inner a.t ⊆ Block.base a.t from
    Finset.filter_subset ..)
  rw [(Block.leaves a.t).1,Block.six] at hk
  have hh' : a.mid.card = (Block.inner a.t).card :=
    Finset.card_image_of_injective _ (Finset.image_injective a.inj)
  rw [a.six,hh'] at hh
  omega

lemma ledge_size (A : Family α) (c : Finset α → Switch α) : (ledge A c).card ≤ 2 * A.card := by
  refine Finset.card_biUnion_le.trans_eq ?_
  rw [Nat.mul_comm]
  exact Finset.sum_const_nat fun _ _ => Frame.ledge_size _

lemma Circuit.spool (h : Circuit O E A c p) : leads A c ⊆ ledge A c := by
  intro f hf
  obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp hf
  have hw := h.wire _ hi
  refine Finset.mem_biUnion.mpr ⟨I,hi,Finset.mem_sdiff.mpr ⟨hw.wing,?_⟩⟩
  exact fun hm => Finset.disjoint_left.mp (c I).b.disj hw.tip_end (Frame.mid_in hm hw.tip_leg)

lemma Circuit.off_sub (h : Circuit O E A c p) (P : Collection α) :
    off E (verts A) P ⊆ ledge A c ∪ roots E A c := by
  intro e he
  obtain ⟨he,hn⟩ := mem_off.mp he
  by_cases hm : e ∈ mains A c
  · obtain ⟨I,hi,hr⟩ := Finset.mem_biUnion.mp hm
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨I,hi,Finset.mem_sdiff.mpr ⟨hr,?_⟩⟩)
    intro hm
    apply hn
    apply (native_disj E (verts A) P).symm.mono_left
    apply (Frame.mid_in hm).trans
    rw [(h.wire _ hi).key]
    exact subset_verts hi
  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he,hm⟩)

lemma Harvest.margin (h : Harvest E A c N D) (hc : Circuit O E A c p) :
    claims E A c D ⊆ ledge A c ∪ roots E A c := by
  intro g hg
  obtain ⟨e,he,hg⟩ := Finset.mem_biUnion.mp hg
  by_cases hh : g = e
  · exact Finset.mem_union_right _ (hh ▸ h.sub he)
  exact Finset.mem_union_left _ (hc.spool (hc.bud_leads
    (e:=e) (Finset.mem_erase.mpr ⟨hh,hg⟩)))

lemma Harvest.blocked (h : Harvest E A c N D) (hr : Packing P) (hn : newRows E (verts A) P = N) :
    Disjoint (off E (verts A) P) (claims E A c D) := by
  apply Finset.disjoint_left.mpr
  intro g hg hgg
  obtain ⟨e,he,hg'⟩ := Finset.mem_biUnion.mp hgg
  obtain ⟨z,hzg,hzv⟩ := Finset.not_disjoint_iff.mp (mem_off.mp hg).2
  apply Finset.disjoint_left.mp (hr.new_disj E (verts A)) hzv
  rw [hn]
  apply subset_verts (h.member he)
  exact Finset.mem_sdiff.mpr ⟨subset_verts hg' hzg,Finset.disjoint_left.mp (native_disj ..) hzv⟩

lemma Harvest.off_price (h : Harvest E A c N D) (hc : Circuit O E A c p) (hp : Piece E)
    (hr : Packing P) (hn : newRows E (verts A) P = N) :
    (off E (verts A) P).card + 2 * N.card + deficit E A c D ≤ 2 * A.card + (roots E A c).card := by
  have hs := Finset.card_le_card (Finset.union_subset (hc.off_sub P) (h.margin hc))
  rw [Finset.card_union_of_disjoint (h.blocked hr hn)] at hs
  have hl := hs.trans (Finset.card_union_le ..)
  have hh := h.charge hc hp
  have hk := ledge_size A c
  omega

lemma pay_smaller (ho : e.card ≤ 3) (hf : f.Nonempty) (hs : f.card ≤ e.card) (O Q : Family α) :
    2 * fee Q f ≤ f.card + (prem O e + 3 + 3 * (e.card - f.card)) := by
  have hn := Finset.card_pos.mpr hf
  unfold prem fee
  split_ifs <;> omega

lemma Harvest.toll_price (h : Harvest E A c N D) (hc : Circuit O E A c p) (ha : Admiss O E)
    (Q : Family α) : toll Q N (verts A) ≤
      (bonus O (Inc E (verts A)) : ℤ) + 3 * N.card + 3 * deficit E A c D := by
  have hd : Disjoint (verts N) (verts A) := by
    exact Finset.sdiff_disjoint.mono_left h.outside
  have hh : ∀ e ∈ D, 2 * fee Q (fruit E A c e) ≤ (fruit E A c e).card +
      (prem O e + 3 + 3 * losses E A c e) := fun e he =>
    pay_smaller (ha.size e (mem_inc.mp (Finset.mem_sdiff.mp (h.sub he)).1).1)
      (hc.fruit_pos (h.sub he)) (hc.fruit_size (h.sub he)) O Q
  have hm := Finset.sum_le_sum hh
  rw [←Finset.mul_sum,←Finset.sum_image h.inj,h.image,Finset.sum_add_distrib,
    ←Finset.sum_image h.inj,h.image,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,smul_eq_mul,h.many,←Finset.mul_sum] at hm
  have hb : bonus O D ≤ bonus O (Inc E (verts A)) :=
    Finset.sum_le_sum_of_subset (h.sub.trans Finset.sdiff_subset)
  have hv : (pos N (verts N)).card = ∑ f ∈ N, f.card := by
    rw [pos_left]
    exact Finset.sum_congr rfl (fun _ hf => by rw [Finset.inter_eq_left.mpr (subset_verts hf)])
  rw [toll,mass,Finset.sdiff_eq_self_of_disjoint hd,hv]
  unfold bill deficit
  unfold bonus at *
  omega

end Liu757

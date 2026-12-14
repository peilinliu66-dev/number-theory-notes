module

public import OPL.Liu757.EqualReduction
public import OPL.Liu757.Margins

@[expose] public section

/-!
# Equality of the residual charge
We count extra rows incident on the interior and redundant exterior
rows in a common set. Its size m is the link count minus two.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a b : Frame α} {u v i l : α}


def surplus (E B : Family α) (a : Frame α) : Family α := (E \ B) \ a.rows

lemma bill_exact (hg : bill O G = 2 * G.card) : G ⊆ O := by
  intro e he
  have ht := bill_lower O (G.erase e)
  have hu := Finset.card_erase_add_one he
  have hs : bill O (G.erase e) + fee O e = bill O G := Finset.sum_erase_add _ _ he
  by_contra hn
  have hh : 3 ≤ fee O e := by unfold fee; split_ifs <;> decide
  omega

namespace Peel
variable (h : Peel O E a B)
include h

lemma counts : (E \ B).card = (surplus E B a).card + 6 := by
  have hx := Finset.card_sdiff_add_card_eq_card h.gone
  rw [a.six] at hx
  exact hx.symm

lemma link_size : (links E {B}).card ≤ 2 + (surplus E B a).card := by
  have hs : links E {B} ⊆ (a.rows \ a.mid) ∪ surplus E B a := by
    intro e he
    obtain ⟨he,hn,hd⟩ := mem_links.mp he
    rw [total_singleton] at hd hn
    by_cases hr : e ∈ a.rows
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hr,fun hh =>
        hd (h.disjoint.symm.mono_left (Frame.mid_in hh))⟩)
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨he,hn⟩,hr⟩)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_right a.ledge_size.le _))

lemma pos_close : (ports E B).card + (pos E a.int).card ≤ 3 * (E \ B).card := by
  have hu : pos (E \ B) a.int = pos E a.int := by
    apply Finset.Subset.antisymm (pos_mono Finset.sdiff_subset (Finset.Subset.refl _))
    intro p hp
    obtain ⟨he,hx,hxe⟩ := mem_pos.mp hp
    exact mem_pos.mpr ⟨Finset.mem_sdiff.mpr ⟨he,fun hb =>
      Finset.disjoint_left.mp (mem_del.mp (h.sub hb)).2 hxe hx⟩,hx,hxe⟩
  have hh := (h.ch.admiss.mono (show E \ B ⊆ E from Finset.sdiff_subset)).pos_bound (verts B ∪ a.int)
  rw [pos_add _ h.disjoint,hu] at hh
  exact hh

lemma score_bound : credit E a.int + score E (layout O B) ≤ L O E := by
  have hb : Inside E {B} := by simpa [Inside] using h.proper
  have hs := h.piece.singleton.score_le hb h.frame.fits.singleton
    (by simpa [verts] using h.disjoint.symm)
  simpa [score] using hs

lemma charge : 2 * pot O B + 2 ≤
    (2 : ℤ) + (surplus E B a).card + (ports E B).card + score E (layout O B) := by
  have hb : Inside E {B} := by simpa [Inside] using h.proper
  have hs := h.piece.singleton.charge hb h.ch.piece (by simpa using h.good) (Finset.singleton_nonempty _)
  rw [total_singleton,Finset.card_singleton,h.piece.singleton.merged_score,
    Finset.sum_singleton] at hs
  have hl := h.link_size
  unfold ports
  omega

lemma ledger :
    bill O (E \ B) = 2 * (E \ B).card ∧
    excess O B = (surplus E B a).card + (idle O E B : ℤ) ∧
    (ports E B).card + (pos E a.int).card = 3 * (E \ B).card := by
  have hh := h.charge
  have hg := h.value
  have hw := h.counts
  have ht := h.tight
  have hi := h.pos_close
  have hs := h.score_bound
  have hp := h.live
  have hb := bill_lower O (E \ B)
  have hv := idle_account h.proper.1 O
  unfold excess at ht ⊢
  unfold credit at hp hs
  omega

lemma all_ordinary : E \ B ⊆ O := bill_exact h.ledger.1

lemma ordinary_card (he : e ∈ E \ B) : e.card = 3 :=
  h.ch.admiss.ordinary.l3.card3 _ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp he).1,h.all_ordinary he⟩)

lemma budget : excess O B = (surplus E B a).card + (idle O E B : ℤ) := h.ledger.2.1

lemma ports_exact : (ports E B).card =
    credit E a.int + 3 * (surplus E B a).card := by
  have ht := h.ledger.2.2
  have hh := h.counts
  have hp := h.live
  unfold credit at *
  omega

lemma ordinary_excess : excess O B ≤ 2 := by
  rcases h.good.bound with hh|⟨hp,hl,_⟩
  · exact hh
  have hk := h.budget
  have hi := idle_account h.proper.1 O
  have hh := h.frame.fits.max_credit
  have hh' := h.live
  have hv := h.ports_exact
  have hs : score E (layout O B) ≤ L O B := score_sub h.proper.1 _
  unfold excess at hk
  omega

lemma few : (surplus E B a).card ≤ 2 := by
  have hh := h.budget
  have ht := h.ordinary_excess
  omega

end Peel

end Liu757

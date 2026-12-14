module

public import OPL.Liu757.Flare
public import OPL.Liu757.Peel

@[expose] public section

/-!
# Re-using a real ordinary arm while introducing a marked arm
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}

namespace Flare

variable (h : Flare (del E U) v e f)
include h

lemma patch (he : e ∈ E ∩ O) (hv : v ∈ U) (hf : f.card ≤ 3)
    (ha : Admiss O (del E U)) (hl : IsL3 (E ∩ O))
    (hm : measure (del E U ∪ {e,f}) < measure E)
    (hd : ∀ x, x ∉ U → deg {e,f} x ≤ deg (Inc E U) x) :
    Amend O E (patchLabel O E U e) (del E U ∪ {e,f}) U := by
  have hg := patchLabel_sub O U (Finset.mem_inter.mp he).1
  have ho : InQ (insert e (del E U ∩ O)) := ha.ordinary.new_leaf
    (hl.mono (Finset.insert_subset he
      (Finset.inter_subset_inter (del_subset _ _) (Finset.Subset.refl _)))) h.left
      (fun hx => h.fresh (verts_mono Finset.inter_subset_left hx))
  refine ⟨⟨h.covered,?_,ho.mono ?_⟩,hm,?_,?_,?_⟩
  · intro g hh
    rcases Finset.mem_union.mp hh with hh|hh
    · exact ha.size _ hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with hh|hh
    · rw [hh,hl.card3 _ he]
    rw [hh];exact hf
  · intro g hh
    obtain ⟨hgo,hg⟩ := Finset.mem_inter.mp (Finset.mem_inter.mp hh).2
    exact Finset.mem_insert.mpr ((Finset.mem_insert.mp hg).imp_right
      (fun h => Finset.mem_inter.mpr ⟨h,hgo⟩))
  · intro g hh; simp [patchLabel,hh]
  · intro I hi
    refine ⟨hi.mono (Finset.inter_subset_right.trans hg),Finset.disjoint_left.mpr ?_⟩
    intro x hx hx'
    have hk := (hi.high hx).trans (deg_subset Finset.inter_subset_right x)
    exact absurd (hk.trans (patchLabel_degree O E e hx')) (by decide)
  · intro x hx
    rw [deg_union h.apart,deg_del_inc E U x]
    exact Nat.add_le_add_left (hd _ hx) _

lemma labelled (he : e ∈ E ∩ O) (hl : IsL3 (E ∩ O)) :
    fee (patchLabel O E U e) e = 2 ∧ f ∉ patchLabel O E U e := by
  have he' := (Finset.mem_inter.mp he).2
  constructor
  · simp [fee,hl.card3 _ he,patchLabel,he']
  intro hf
  rcases Finset.mem_insert.mp (Finset.mem_inter.mp hf).2 with hx|hx
  · exact h.ne hx.symm
  exact h.fresh (subset_verts hx h.right)

lemma price (he : e ∈ E ∩ O) (hl : IsL3 (E ∩ O)) :
    pot O (del E U) + 5 ≤
      pot (patchLabel O E U e) (del E U ∪ {e,f}) + fee (patchLabel O E U e) f := by
  have hp := h.plus
  have hn := Finset.card_le_card h.ext
  rw [Finset.card_insert_of_notMem h.fresh] at hn
  have hb : bill (patchLabel O E U e) (del E U) = bill O (del E U) :=
    bill_agree (fun _ hh => by simp [patchLabel,hh])
  have h₂ : bill (patchLabel O E U e) {e,f} = 2 + fee (patchLabel O E U e) f := by
    simp [bill,h.ne,(h.labelled he hl).1]
  unfold pot potOn
  rw [bill_add _ h.apart,hb,h₂]
  omega

lemma ledger (hx : Piece E) (hz : L O E = 0) (hu : del E U ⊂ E)
    (ha : Amend O E Q (del E U ∪ {e,f}) U)
    (hr : Reduces (del E U ∪ {e,f}) P) (hg : ∀ B ∈ P, Good Q B)
    (hc : ∀ V, Disjoint V U → (pos E V).card ≤ (pos (del E U ∪ {e,f}) V).card + k) :
    Rewired O E Q (del E U ∪ {e,f}) U P k := by
  have nh := hr.new_eq rfl h.apart.symm (h.need hr)
  refine ⟨hx,hz,ha,hu,hr,hg,by rw [nh],hr.special nh ?_,hc⟩
  have hv (g : Finset α) (hg : g ∈ ({e,f} : Family α)) : v ∈ g := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl|rfl
    · exact h.left
    exact h.right
  exact fun _ hi _ hj => Finset.not_disjoint_iff.mpr ⟨v,hv _ hi,hv _ hj⟩

end Flare
end Liu757

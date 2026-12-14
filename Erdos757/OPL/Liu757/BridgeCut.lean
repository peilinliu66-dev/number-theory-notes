module

public import OPL.Liu757.VoyagePrice

@[expose] public section

/-!
# A three-edge cannot be the sole link between two edge-bearing sides
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


lemma Piece.edge_contacts (hp : Piece E) (hs : B ⊆ E) (hn : B.Nonempty)
    (hk : (E \ B).Nonempty) : 2 ≤ (verts B ∩ verts (E \ B)).card := by
  have h : Piece (B ∪ (E \ B)) := by rw [Finset.union_sdiff_of_subset hs];exact hp
  exact h.two_cut Finset.disjoint_sdiff hn hk

lemma Piece.no_bridge (hp : Piece E) (hm : ∀ e ∈ E, e.card ≤ 3)
    (hs : B ⊆ E) (hn : B.Nonempty) (he : e ∈ E) (hnot : e ∉ B)
    (hd : Disjoint e (verts B)) : 2 ≤ (Inc (E \ B) (verts B)).card := by
  by_contra! hlt
  obtain ⟨f,hf,hnf,hb⟩ := links_live hp.joined ⟨hs,fun h => hnot (h he)⟩ hn
  have hne : e ≠ f := fun hh => hb (hh ▸ hd)
  let R := (E \ B).erase f
  have hR : R ⊆ E := (Finset.erase_subset ..).trans Finset.sdiff_subset
  have hc : Disjoint (verts R) (verts B) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨a,ha,hi⟩ := mem_verts.mp hi
    obtain ⟨hne,ha⟩ := Finset.mem_erase.mp ha
    have hh : a ∈ Inc (E \ B) (verts B) := mem_inc.mpr ⟨ha,Finset.not_disjoint_iff.mpr ⟨i,hi,hj⟩⟩
    have hg : f ∈ Inc (E \ B) (verts B) := mem_inc.mpr ⟨Finset.mem_sdiff.mpr ⟨hf,hnf⟩,hb⟩
    exact hne (Finset.card_le_one.mp (by omega) a hh f hg)
  have hu : R.Nonempty := ⟨e,Finset.mem_erase.mpr ⟨hne,Finset.mem_sdiff.mpr ⟨he,hnot⟩⟩⟩
  have hv : f ∈ E \ R := Finset.mem_sdiff.mpr ⟨hf,by simp [R]⟩
  have h₁ := hp.edge_contacts hs hn ⟨e,Finset.mem_sdiff.mpr ⟨he,hnot⟩⟩
  have h₂ := hp.edge_contacts hR hu ⟨f,hv⟩
  have h₃ : verts B ∩ verts (E \ B) ⊆ f := by
    intro i hi
    obtain ⟨hb,hg⟩ := Finset.mem_inter.mp hi
    obtain ⟨a,ha,hi⟩ := mem_verts.mp hg
    by_cases eq : a = f
    · exact eq ▸ hi
    exact False.elim (Finset.disjoint_left.mp hc (subset_verts (show a ∈ R from
      Finset.mem_erase.mpr ⟨eq,ha⟩) hi) hb)
  have h₄ : verts R ∩ verts (E \ R) ⊆ f := by
    intro i hi
    obtain ⟨hb,hg⟩ := Finset.mem_inter.mp hi
    obtain ⟨a,ha,hi⟩ := mem_verts.mp hg
    by_cases eq : a = f
    · exact eq ▸ hi
    obtain ⟨ha,hna⟩ := Finset.mem_sdiff.mp ha
    have hh : a ∈ B := by
      by_contra hh
      exact hna (Finset.mem_erase.mpr ⟨eq,Finset.mem_sdiff.mpr ⟨ha,hh⟩⟩)
    exact False.elim (Finset.disjoint_left.mp hc hb (subset_verts hh hi))
  have h₅ := Finset.card_le_card (Finset.union_subset h₃ h₄)
  rw [Finset.card_union_of_disjoint (hc.symm.mono Finset.inter_subset_left
    Finset.inter_subset_left)] at h₅
  have := hm f hf
  omega

end Liu757

module

public import OPL.Liu757.Stitch

@[expose] public section

/-!
# Monotone enlargement of edges of a critical connected piece
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


structure Expanded (B M : Family α) (φ : Finset α → Finset α) : Prop where
  eq : M = B.image φ
  up : ∀ e ∈ B, e ⊆ φ e

namespace Expanded
variable {φ : Finset α → Finset α} (h : Expanded B M φ)
include h

lemma onto (he : e ∈ B) : φ e ∈ M := h.eq.symm ▸ Finset.mem_image_of_mem φ he
lemma back (hg : g ∈ M) : ∃ e ∈ B, φ e = g := Finset.mem_image.mp (h.eq ▸ hg)

lemma cover (ht : IsTransversal B T) : IsTransversal M T := by
  intro g hg
  obtain ⟨e,he,rfl⟩ := h.back hg
  obtain ⟨u,hu⟩ := ht e he
  exact ⟨u,Finset.inter_subset_inter (h.up e he) (Finset.Subset.refl _) hu⟩

lemma tau (hc : Clean B) : τ M ≤ τ B := by
  obtain ⟨T,ht⟩ := hc.opt
  exact (tau_le (h.cover ht.1)).trans_eq ht.2

lemma joined (hb : Joined B) : Joined M := by
  intro F hs hn hne hd
  let A := B.filter (fun e => φ e ∈ F)
  obtain ⟨g,hg⟩ := hn
  obtain ⟨e,he,rfl⟩ := h.back (hs hg)
  obtain ⟨g',hg'⟩ := hne
  obtain ⟨hg',hng⟩ := Finset.mem_sdiff.mp hg'
  obtain ⟨e',he',rfl⟩ := h.back hg'
  have hA : A.Nonempty := ⟨e,Finset.mem_filter.mpr ⟨he,hg⟩⟩
  have hB : (B \ A).Nonempty :=
    ⟨e',Finset.mem_sdiff.mpr ⟨he',fun ha => hng (Finset.mem_filter.mp ha).2⟩⟩
  obtain ⟨u,hu,hu'⟩ := Finset.not_disjoint_iff.mp (hb A (Finset.filter_subset ..) hA hB)
  obtain ⟨a,ha,hax⟩ := mem_verts.mp hu
  obtain ⟨b,hb,hbx⟩ := mem_verts.mp hu'
  obtain ⟨ha,hf⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := Finset.mem_sdiff.mp hb
  exact Finset.disjoint_left.mp hd (subset_verts hf (h.up a ha hax))
    (subset_verts (Finset.mem_sdiff.mpr ⟨h.onto hb,
      fun hh => hb' (Finset.mem_filter.mpr ⟨hb,hh⟩)⟩) (h.up b hb hbx))

lemma piece (hb : Piece B) (ht : τ B ≤ τ M) : Piece M := by
  refine ⟨by rw [h.eq]; exact hb.ne.image _,?_,?_,h.joined hb.joined⟩
  · intro g hg
    obtain ⟨e,he,rfl⟩ := h.back hg
    exact (hb.clean e he).mono (h.up e he)
  intro g hg
  obtain ⟨e,he,rfl⟩ := h.back hg
  obtain ⟨T,hT⟩ := (hb.clean.mono (Finset.erase_subset e B)).opt
  apply lt_of_le_of_lt _ ((hb.crit _ he).trans_le ht)
  rw [←hT.2]
  apply tau_le
  intro I hi
  obtain ⟨hn,hi⟩ := Finset.mem_erase.mp hi
  obtain ⟨W,hw,rfl⟩ := h.back hi
  obtain ⟨u,hu⟩ := hT.1 _ (Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,hw⟩)
  exact ⟨_,Finset.inter_subset_inter (h.up _ hw) (Finset.Subset.refl _) hu⟩

end Expanded

def grow (B : Family α) (U f : Finset α) : Family α := insert f (B.erase U)

lemma grow_up (hu : U ∈ B) (hf : U ⊆ f) :
    Expanded B (grow B U f) (fun I => if I = U then f else I) := by
  constructor
  · ext I
    simp only [grow,Finset.mem_insert,Finset.mem_erase,Finset.mem_image]
    constructor
    · rintro (rfl|⟨hn,hi⟩)
      · exact ⟨U,hu,if_pos rfl⟩
      exact ⟨I,hi,if_neg hn⟩
    rintro ⟨W,hw,rfl⟩
    split_ifs with hh
    · exact Or.inl rfl
    exact Or.inr ⟨hh,hw⟩
  intro I _
  split_ifs with hh
  · rwa [hh]
  exact Finset.Subset.refl _

end Liu757

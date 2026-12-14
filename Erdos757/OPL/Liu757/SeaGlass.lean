module

public import OPL.Liu757.Terminals

@[expose] public section

/-!
# Linearity for the second merge: only the two middle arms must be separate
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

lemma BareAt.alone {k : Fin 7} (h : d.BareAt k) (hg : g ∈ d.land) (hk : d.ρ k ∈ g) :
    (d.close g ∩ verts d.core).card ≤ 1 := by
  have hs : d.close g ∩ verts d.core ⊆ {d.collapse (d.ρ k)} := by
    intro i hi
    obtain ⟨hi,hc⟩ := Finset.mem_inter.mp hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    have hc' : x ∈ verts d.core := by
      by_cases he : x = d.t
      · subst x;exact d.loc 4
      rwa [collapse,fuse_other he] at hc
    rw [d.names] at hc'
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc'
    rw [h g hg hk j hx];exact Finset.mem_singleton_self _
  exact (Finset.card_le_card hs).trans_eq (Finset.card_singleton _)

lemma linear_merge (hw : d.secure) (ha : Arms d e f) (hd : Disjoint e f)
    (hy : d.BareAt 2) (hz : d.BareAt 3) : IsL3 d.seam := by
  have hm := ha.smooth hw hd
  have hc : ∀ I ∈ d.fixed, ∀ g ∈ d.land ∩ d.O, (d.close g ∩ I).card ≤ 1 := by
    intro I hi g hg
    obtain ⟨hg,ho⟩ := Finset.mem_inter.mp hg
    have hs := Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl (d.close g))
      (show I ⊆ verts d.core from (subset_verts hi).trans d.internal))
    rcases Finset.mem_insert.mp hi with rfl|hi
    · by_cases h2 : d.ρ 2 ∈ g
      · exact hs.trans (hy.alone hg h2)
      by_cases h3 : d.ρ 3 ∈ g
      · exact hs.trans (hz.alone hg h3)
      have hb : d.close g ∩ d.top ⊆ {d.point} := by
        intro i hi
        obtain ⟨hi,hv⟩ := Finset.mem_inter.mp hi
        simp only [top,Finset.mem_insert,Finset.mem_singleton] at hv
        rcases hv with rfl|rfl|rfl
        · exact Finset.mem_singleton_self _
        · exact (h2 (d.fetch hi (d.nodup (by decide)))).elim
        exact (h3 (d.fetch hi (d.nodup (by decide)))).elim
      exact (Finset.card_le_card hb).trans_eq (Finset.card_singleton _)
    rw [Finset.mem_singleton.mp hi]
    apply le_trans (Finset.card_le_card _) (d.narrow hg ho)
    intro i hi
    obtain ⟨hi,hf⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_inter.mpr ⟨hf,d.fetch hi (fun h' => Finset.disjoint_left.mp d.cross
      (h'.symm ▸ (show d.point ∈ d.top from Finset.mem_insert_self ..)) hf)⟩
  constructor
  · intro g hg
    rcases Finset.mem_union.mp hg with hg|hg
    · rcases Finset.mem_insert.mp hg with rfl|hg
      · exact d.head3
      exact (Finset.mem_singleton.mp hg).symm ▸ d.tail3
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hg
    exact (hm.size (Finset.mem_inter.mp hk).1).trans (d.old_labels.l3.card3 k hk)
  intro k hk l hl hn
  rcases Finset.mem_union.mp hk with hk|hk <;> rcases Finset.mem_union.mp hl with hl|hl
  · simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at hk hl
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl
    · exact (hn rfl).elim
    · rw [Finset.disjoint_iff_inter_eq_empty.mp d.cross];simp
    · rw [Finset.disjoint_iff_inter_eq_empty.mp d.cross.symm];simp
    exact (hn rfl).elim
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    rw [Finset.inter_comm];exact hc _ hk _ hi
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    exact hc _ hl _ hi
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
  exact ha.image_cross hd hi hj hn

lemma failed_merge (hw : d.secure) (ha : Arms d e f) (hd : Disjoint e f)
    (hy : d.BareAt 2) (hz : d.BareAt 3) : ∃ D, Hazard d.seam D :=
  hazard (linear_merge hw ha hd hy hz) (fun hh => ha.stop hw hd ((ha.smooth hw hd).valid hh))

end Dock
end Liu757

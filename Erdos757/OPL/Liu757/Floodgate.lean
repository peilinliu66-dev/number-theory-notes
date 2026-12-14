module

public import OPL.Liu757.Cambio

@[expose] public section

/-!
# Linearity through a disjoint merge with separate arms
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

lemma Arms.exclusive (h : Arms d e f) (hg : g ∈ d.land) (hx : d.point ∈ d.close g) :
    g = e ∨ g = f := by
  by_cases ht : d.t ∈ g
  · exact .inr (h.second.only hg ht)
  rw [close,collapse,fuse_same ht] at hx
  exact .inl (h.first.only hg hx)

lemma Arms.image_cross (h : Arms d e f) (hd : Disjoint e f)
    (hk : U ∈ d.land ∩ d.O) (hl : V ∈ d.land ∩ d.O)
    (hn : d.close U ≠ d.close V) : (d.close U ∩ d.close V).card ≤ 1 := by
  by_cases hp : d.point ∈ d.close U ∩ d.close V
  · have hh : Disjoint U V := by
      obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hp
      rcases h.exclusive (Finset.mem_inter.mp hk).1 h₁ with rfl|rfl <;>
        rcases h.exclusive (Finset.mem_inter.mp hl).1 h₂ with rfl|rfl
      · exact (hn rfl).elim
      · exact hd
      · exact hd.symm
      exact (hn rfl).elim
    have he : d.close U ∩ d.close V ⊆ {d.point} := by
      intro z hz
      apply Finset.mem_singleton.mpr
      by_contra h'
      exact Finset.disjoint_left.mp hh (d.fetch (Finset.mem_inter.mp hz).1 h')
        (d.fetch (Finset.mem_inter.mp hz).2 h')
    exact (Finset.card_le_card he).trans_eq (Finset.card_singleton _)
  have hs : d.close U ∩ d.close V ⊆ U ∩ V := by
    intro z hz
    have hx : z ≠ d.point := fun h' => hp (h' ▸ hz)
    exact Finset.mem_inter.mpr ⟨d.fetch (Finset.mem_inter.mp hz).1 hx,
        d.fetch (Finset.mem_inter.mp hz).2 hx⟩
  exact (Finset.card_le_card hs).trans (d.old_labels.l3.linear U hk V hl
    (fun hh => hn (congrArg d.close hh)))

lemma Single.linear (h : d.Single) (hw : d.secure) (ha : Arms d e f) (hd : Disjoint e f) :
    IsL3 d.seam := by
  have hm := ha.smooth hw hd
  have hc : ∀ I ∈ d.fixed, ∀ g ∈ d.land ∩ d.O, (d.close g ∩ I).card ≤ 1 := by
    intro I hi g hg
    exact (Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl _) (fun _ =>
       fun hh => d.internal (subset_verts hi hh)))).trans (h.hits (Finset.mem_inter.mp hg).1)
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
end Dock
end Liu757

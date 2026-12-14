module

public import OPL.Liu757.LightBridge

@[expose] public section

/-!
# Contacts compelled by the surviving intact block
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

abbrev Anchor (d : Dock α) := d.rack d.E d.seam d.deck ∅ d.close ∅ 0

def Few (d : Dock α) : Prop :=
  ∀ P, Reduces d.deck P → P.card ≤ 1 + d.Anchor.a P

/-- A pair of genuine, different arms through opposite tips. -/
structure Arms (d : Dock α) (e f : Finset α) : Prop where
  first : Pendant d.land e d.point
  second : Pendant d.land f d.t
  diff : e ≠ f

namespace Arms
variable (h : Arms d e f)
include h

lemma left : d.t ∉ e := fun ht => h.diff (h.second.only h.first.edge ht)
lemma right : d.point ∉ f := fun hv => h.diff (h.first.only h.second.edge hv).symm
lemma xsin : d.point ∈ d.close e := d.into h.first.tip d.diff
lemma ysin : d.point ∈ d.close f := Finset.mem_image.mpr ⟨_,h.second.tip,fuse_apply ..⟩

lemma two_row (hh : Smooth d) (ha : Admiss d.seam d.deck) (hn : Few d) :
    ∃ I, Intact d.seam d.deck I ∧ d.point ∈ I ∧ e ∈ d.O ∧ f ∈ d.O ∧
      (∃ u ∈ e, u ∈ I ∧ u ∉ verts d.core) ∧ (∃ v ∈ f, v ∈ I ∧ v ∉ verts d.core) := by
  obtain ⟨P,hp⟩ := ha.clean.reduce
  have hb := hh.vault ha
  have ht := hh.refit ha
  have hq : Piece d.deck := hb.survived hp rfl (hn _ hp)
  have hi : ∀ I, Scored d.seam d.deck I → d.point ∈ I ∨ migrants d.deck ∅ d.core I := by
    intro I hg
    by_cases hx : d.point ∈ I
    · exact .inl hx
    exact .inr (ht.toHeads.migrate hg.1 hx)
  obtain ⟨I,hI,hx⟩ := hb.centered rfl hq hi
  change Intact d.seam d.deck I at hI
  obtain ⟨a,hf,rfl⟩ := hI.1.frame
  have pick : ∀ z ∈ d.land, d.point ∈ d.close z →
      z ∈ d.O ∧ ∃ u ∈ z, u ∈ a.int ∧ u ∉ verts d.core := by
    intro z hz hx'
    have he : d.close z ∈ d.deck := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
    obtain ⟨h1,u,h2,h3,h4⟩ := Claim.off ht.toHeads ha (d.top_here _) hf hI.2 hx he (hh.new _ hz) hx'
    exact ⟨(hh.labels hz).mp h1,u,d.fetch h2 (fun he => h4 (by subst u;exact d.loc _)),h3,h4⟩
  obtain ⟨h1,h3⟩ := pick e h.first.edge h.xsin
  obtain ⟨h2,h4⟩ := pick f h.second.edge h.ysin
  exact ⟨_,hI,hx,h1,h2,h3,h4⟩

lemma pt_high (hh : Smooth d) : 3 ≤ deg d.deck d.point := by
  let T : Family α := {d.top,d.close e,d.close f}
  have hc : T.card = 3 := Finset.card_eq_three.mpr
    ⟨_,_,_,(hh.new _ h.first.edge).symm,(hh.new _ h.second.edge).symm,
      fun ht => h.diff (hh.inj h.first.edge h.second.edge ht),rfl⟩
  have ha : ∀ i ∈ d.land, d.point ∈ d.close i → d.close i ∈ d.deck.filter (d.point ∈ ·) :=
    fun i hi hx => Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi),hx⟩
  have hv : T ⊆ d.deck.filter (d.point ∈ ·) := Finset.insert_subset
    (Finset.mem_filter.mpr ⟨d.top_here _,Finset.mem_insert_self ..⟩)
    (Finset.insert_subset (ha _ h.first.edge h.xsin) (Finset.singleton_subset_iff.mpr
      (ha _ h.second.edge h.ysin)))
  exact hc.ge.trans (Finset.card_le_card hv)

lemma tall_outer (hh : Smooth d) (ha : Admiss d.seam d.deck) (hn : Few d)
    (he : ∀ v ∈ e, v ∉ verts d.core → 3 ≤ deg d.E v)
    (hf : ∀ v ∈ f, v ∉ verts d.core → 3 ≤ deg d.E v) : False := by
  obtain ⟨I,hI,hx,h1,h2,⟨u,hu,hi,ho⟩,⟨v,hv,hj,hp⟩⟩ := h.two_row hh ha hn
  have ux : d.point ≠ u := by rintro rfl;exact ho (d.loc _)
  have vx : d.point ≠ v := by rintro rfl;exact hp (d.loc _)
  have he' := hh.voyage.external _ ho
  have hf' := hh.voyage.external _ hp
  have hz : ∀ y : α, deg (∅ : Family α) y = 0 := by intro i;simp [deg]
  rw [hz,Nat.add_zero] at he' hf'
  apply hI.two_tall hx hi hj ux vx _ (h.pt_high hh) ((he _ hu ho).trans he') ((hf _ hv hp).trans hf')
  intro heq;subst v
  have inj : d.close e ≠ d.close f := fun hh' => h.diff (hh.inj h.first.edge h.second.edge hh')
  have hl := Finset.card_le_one.mp (ha.ordinary.l3.linear (d.close e)
    (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ h.first.edge),
      (hh.labels h.first.edge).mpr h1⟩) (d.close f)
    (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ h.second.edge),
      (hh.labels h.second.edge).mpr h2⟩) inj)
  have ut : u ≠ d.t := fun hv => ho (by subst u;exact d.loc _)
  exact ux (hl _ (Finset.mem_inter.mpr ⟨h.xsin,h.ysin⟩) _
    (Finset.mem_inter.mpr ⟨d.into hu ut,d.into hv ut⟩))

end Arms
end Dock
end Liu757

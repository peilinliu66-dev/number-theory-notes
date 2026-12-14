module

public import OPL.Liu757.InnerPrice

@[expose] public section

/-!
# Block deficits in subcubic sparse ordinary families
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


structure Modest (O E : Family α) : Prop where
  adm : Admiss O E
  plain : E ⊆ O
  low : ∀ x ∈ verts E, deg E x ≤ 3

namespace Modest
variable (h : Modest O E)
include h

lemma inq : InQ E := h.adm.ordinary.mono (Finset.subset_inter (Finset.Subset.refl _) h.plain)

lemma deficit :
    L O E + 3 * (layout O E).card + 3 * E.card ≤ 3 * (verts E).card ∧
    L O E ≤ 2 * (layout O E).card := by
  have ha := (chosen O E).1
  have hp : ∑ I ∈ layout O E, (pos E I).card = (pos E (verts (layout O E))).card :=
    pos_sum ha.disj E
  have hs : ∑ I ∈ layout O E, (credit E I + (pos E I).card) = (layout O E).card * 18 := by
    apply Finset.sum_const_nat
    intro I hi
    have := (chosen_scored hi).2
    unfold credit at *
    omega
  rw [Finset.sum_add_distrib,hp] at hs
  have ht : (verts (layout O E)).card = (layout O E).card * 7 := by
    rw [verts,Finset.card_biUnion ha.disj]
    exact Finset.sum_const_nat (fun I hi => (ha.fits _ hi).seven)
  have hl := ha.sub
  have hu := pos_add E (Finset.disjoint_sdiff : Disjoint (verts (layout O E)) (verts E \ verts (layout O E)))
  have hh := Finset.sum_le_sum (s:=verts E \ verts (layout O E))
    (fun x hx => h.low x (Finset.mem_sdiff.mp hx).1)
  rw [←pos_right,Finset.sum_const,smul_eq_mul] at hh
  rw [Finset.union_sdiff_of_subset hl,pos_right E (verts E),l3_weight h.inq.l3] at hu
  have := Finset.card_sdiff_add_card_eq_card hl
  have hb := Finset.sum_le_sum (s:=layout O E)
    (fun _ hi => (chosen_scored hi).1.max_credit)
  rw [Finset.sum_const,smul_eq_mul] at hb
  unfold L score
  omega

lemma weak (hg : Good O E) (ht : (verts E).card ≤ E.card + 3) : pot O E ≤ 2 := by
  obtain ⟨ha,hb⟩ := h.deficit
  rcases hg.bound with hh|⟨hh,_⟩
  · unfold excess at hh
    omega
  omega

lemma no_intact (ht : (verts E).card ≤ E.card + 2) (hi : Fits O E I) (hc : credit E I = 2) :
    False := by
  obtain ⟨a,ha,rfl⟩ := hi.frame
  have hn := Finset.card_sdiff_add_card_eq_card ha.inside
  rw [a.seven] at hn
  have hh := inc_card_add_del E a.int
  rw [ha.intact hc,a.six] at hh
  have hv : verts (del E a.int) ⊆ verts E \ a.int := fun _ hh =>
    Finset.mem_sdiff.mpr ⟨verts_mono (del_subset ..) hh,
      Finset.disjoint_left.mp (verts_del_disjoint ..) hh⟩
  rcases (del E a.int).eq_empty_or_nonempty with hd|hd
  · have hk := Finset.card_le_card (show a.ext ⊆ verts E \ a.int from
      fun x hx => Finset.mem_sdiff.mpr ⟨ha.ends hx,Finset.disjoint_left.mp a.disj hx⟩)
    rw [hd,Finset.card_empty] at hh
    rw [a.two] at hk
    omega
  have := h.inq.gap _ (del_subset ..) hd
  have := Finset.card_le_card hv
  omega

lemma tight (hg : Good O E) (ht : (verts E).card ≤ E.card + 2) (hp : 2 ≤ pot O E) :
    PairCompatible E := by
  have he : L O E = (layout O E).card := by
    have hh : L O E = (layout O E).card * 1 := Finset.sum_const_nat
      (fun _ hi => by
        have hx := chosen_scored hi
        exact (hx.cases.resolve_left (fun hq => h.no_intact ht hx.1 hq.2)).2)
    simpa using hh
  have := h.deficit
  rcases hg.bound with hh|hh
  · unfold excess at hh
    omega
  exact hh.2.2

end Modest
end Liu757

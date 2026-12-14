module

public import OPL.Liu757.Wharf

@[expose] public section

/-!
# A successful account on both types of replacement
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

namespace Refit
variable (h : Refit d E Q M G σ Δ c)
include h

lemma rate_one (hs : D ⊆ M) (hp : Piece D) (hn : ¬ D ⊆ del E (verts d.core))
    (hi : c = 1) : debit Q M G d.core D ≤ 6 := by
  obtain ⟨U,hu,hc,hx,ht,hf⟩ := h.extra hi
  have hmo := Finset.inter_subset_inter hs (Finset.Subset.refl Q)
  have hh : deg (M ∩ Q) (d.ρ 1) ≤ 1 := by
    have ha : ∀ I ∈ M ∩ Q, d.ρ 1 ∈ I → I = d.top := by
      intro I hi h1
      exact (ht I (Finset.mem_inter.mp hi).1 h1).resolve_right
        (fun hh => hf _ hi (hh ▸ Finset.Subset.refl _))
    apply Finset.card_le_one.mpr
    intro e he f hf
    obtain ⟨he,hi⟩ := Finset.mem_filter.mp he
    obtain ⟨hf,hj⟩ := Finset.mem_filter.mp hf
    exact (ha _ he hi).trans (ha _ hf hj).symm
  have hm : ∀ I, Scored Q D I → migrants M G d.core I := by
    intro I hi
    have hc := hi.1.mono hmo
    exact h.migrate hc (fun hh' => by have := hc.high hh';omega)
  have he := h.good hs hp
  rcases he.bound with h1|⟨h1,h2,hpc⟩
  · have hh := roll_score (G:=G) (C:=d.core) hs (layout Q D) (chosen Q D).1
      (fun I hI => ⟨(chosen_scored hI).2,hm I (chosen_scored hI)⟩)
    change 3 * L Q D ≤ _ at hh
    unfold debit excess at *;omega
  have huv : U ∈ D := by
    by_contra ha
    have hd := hpc.not_tip (h.need hs hn hpc) (fun hh => h.big (hs hh))
    have ht' : deg D (d.ρ 1) ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro I hi J hj
      obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
      exact ((ht _ (hs hi) hi').resolve_right (fun hh => ha (hh ▸ hi))).trans
        ((ht _ (hs hj) hj').resolve_right (fun hh => ha (hh ▸ hj))).symm
    omega
  exact (d.src.toChallenge.no_lengthen (h.short hs) (h.admiss.mono hs) hp huv hc
    (fun _ h' => hf _ (hmo h')) (fun hg => h.erase (verts_mono hs hg)) h1.ge h2 hpc).elim

lemma sound : (d.rack E Q M G σ Δ c).Sound := by
  refine ⟨h.move',h.admiss,h.high,h.lin,h.count,h.ghost,d.internal,d.apart,h.head,h.tail,
    Finset.mem_insert_self ..,d.head3,d.tail3,fun _ => h.good,?_,h.vis,?_,fun _ => h.basic⟩
  · intro D hs hp
    exact d.sea_piece (fun I hi => mem_del.mpr ⟨h.upper (mem_del.mp (hs hi)).1,(mem_del.mp (hs hi)).2⟩) hp
  intro D hs hp hn
  change D ⊆ M at hs
  change debit Q M G d.core D ≤ 6 + (6 - 6 * (c : ℤ))
  by_cases hc : c = 1
  · have := h.rate_one hs hp hn hc;omega
  have hh : debit Q M G d.core D ≤ 12 := by
    apply hinge_debit (x:=d.ρ 1) hs _ (h.good hs hp)
    intro I hi
    by_cases hv : d.ρ 1 ∈ I
    · exact .inl hv
    exact .inr (h.migrate (hi.1.mono (Finset.inter_subset_inter hs (Finset.Subset.refl _))) hv)
  have := h.lin;omega

end Refit
end Dock
end Liu757

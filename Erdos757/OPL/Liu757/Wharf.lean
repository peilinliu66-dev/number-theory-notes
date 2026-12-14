module

public import OPL.Liu757.Elongate

@[expose] public section

/-!
# Debiting foreign pieces after the identification
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

lemma figure (d : Dock α) : Figure d.O d.E d.core := ⟨.inl ⟨_,d.inj,rfl⟩,d.sub⟩

lemma sea (d : Dock α) : Admiss d.O (del d.E (verts d.core)) := by
  obtain ⟨x,hx⟩ := d.src.piece.clean _ d.src.mark
  apply (d.src.cover hx).mono
  intro e he
  exact mem_del.mpr ⟨(mem_del.mp he).1, Finset.disjoint_singleton_right.mpr
    (fun hv => Finset.disjoint_left.mp (mem_del.mp he).2 hv (subset_verts (d.figure.mark d.src) hx))⟩

lemma sea_piece (d : Dock α) (hs : D ⊆ del d.E (verts d.core)) (hp : Piece D) : Good d.O D := by
  have hss : D ⊂ d.E := by
    refine (Finset.ssubset_iff_of_subset (hs.trans (del_subset ..))).mpr ⟨_,d.src.mark,?_⟩
    intro hz
    obtain ⟨x,hx⟩ := d.src.piece.clean _ d.src.mark
    exact Finset.disjoint_left.mp (mem_del.mp (hs hz)).2 hx (subset_verts (d.figure.mark d.src) hx)
  exact d.src.ih _ _ (measure_lt hss) (d.sea.mono hs) hp

def rack (d : Dock α) (E Q M G : Family α) (σ : Finset α → Finset α)
    (Δ : Family α) (c : ℕ) : Vault α :=
  ⟨d.O,E,Q,M,d.core,G,σ,Δ,d.top,d.foot,d.ρ 1,d.ρ 0,c⟩

structure Refit (d : Dock α) (E Q M G : Family α) (σ : Finset α → Finset α)
    (Δ : Family α) (c : ℕ) : Prop extends Heads d E Q M G where
  move' : Voyage d.O E Q M d.core G d.fixed σ Δ
  upper : E ⊆ d.E
  admiss : Admiss Q M
  big : ∀ {e}, e ∈ M → 2 ≤ e.card
  high : 2 ≤ pot Q M
  small : measure M + 1 < measure d.E
  lin : c ≤ 1
  count : Δ.card ≤ c
  ghost : ∀ U, (pos G U).card ≤ c
  head : d.top ∈ M
  vis : ∀ e ∈ M, e ∉ del E (verts d.core) → ¬Disjoint e (d.top ∪ d.foot)
  extra : c = 1 → ∃ U ∈ M, U.card = 2 ∧ d.ρ 1 ∈ U ∧
    (∀ f ∈ M, d.ρ 1 ∈ f → f = d.top ∨ f = U) ∧ (∀ f ∈ M ∩ Q, ¬ U ⊆ f)

namespace Refit
variable (h : Refit d E Q M G σ Δ c)
include h

lemma short (hs : D ⊆ M) : measure D + 1 < measure d.E := by
  have := Finset.card_le_card hs
  have hv := Finset.card_le_card (verts_mono hs)
  have hb := h.small
  unfold measure at *;omega

lemma good (hs : D ⊆ M) (hp : Piece D) : Good Q D :=
  d.src.ih _ _ (by have := h.short hs;omega) (h.admiss.mono hs) hp

lemma need (hs : D ⊆ M) (hn : ¬ D ⊆ del E (verts d.core)) (hc : PairCompatible D) :
    d.ρ 1 ∈ verts D := by
  obtain ⟨e,he,ho⟩ := Finset.not_subset.mp hn
  obtain ⟨v,hv,hw⟩ := Finset.not_disjoint_iff.mp (h.vis _ (hs he) ho)
  by_contra ha
  have ht : d.top ∉ D := fun hh => ha (subset_verts hh (Finset.mem_insert_self ..))
  have hl : d.foot ∉ D := by
    intro hf
    have hh : Pendant D d.foot (d.ρ 0) := ⟨hf,h.tail.tip,fun hi => h.tail.only (hs hi)⟩
    exact hh.fails (by rw [d.tail3];decide) hc
  have hd : D ⊆ M \ d.fixed := fun I hi => Finset.mem_sdiff.mpr ⟨hs hi,by
    simp only [fixed,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl) <;> contradiction⟩
  have hv' : v ∈ verts d.core := by
    rcases Finset.mem_union.mp hw with hw|hw
    · exact d.internal (subset_verts (Finset.mem_insert_self ..) hw)
    exact d.internal (subset_verts (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hw)
  have h2 := (hc.not_tip (subset_verts he hv) (fun hh => h.big (hs hh))).trans (deg_subset hd v)
  have hh := h.thin v hv' (fun hn => ha (hn ▸ subset_verts he hv))
  omega

lemma basic (hs : D ⊆ M) (hp : Piece D) (hn : ¬ D ⊆ del E (verts d.core))
    (hx : d.ρ 1 ∉ verts D) : debit Q M G d.core D ≤ 6 := by
  apply clean_debit hs _ (h.good hs hp) (fun hc => hx (h.need hs hn hc))
  intro I hi
  exact h.migrate (hi.1.mono (Finset.inter_subset_inter hs (Finset.Subset.refl _)))
    (fun hh => hx (hi.1.sub hh))

end Refit
end Dock
end Liu757

module

public import OPL.Liu757.LedgerRoll

@[expose] public section

/-!
# Old exterior components: slots and positions after transporting the links
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


/-- Θ is the unchanged exterior, Δ the rows that may have lost an exterior incidence. -/
structure Voyage (O E Q M C G A : Family α) (σ : Finset α → Finset α) (Δ : Family α) : Prop where
  fromOld : Sharp O E
  cut : del E (verts C) ⊂ E
  hold : ∀ e ∈ del E (verts C), e ∈ Q ↔ e ∈ O
  map : ∀ e ∈ E \ C, e ∉ Δ → σ e ∈ M \ A
  lift : ∀ e ∈ E \ C, e ∉ Δ → ∀ i ∈ e, i ∉ verts C → i ∈ σ e
  pure : ∀ e ∈ E \ C, e ∉ Δ → σ e ∈ del E (verts C) → σ e = e
  inject : ∀ e ∈ E \ C, e ∉ Δ → ∀ f ∈ E \ C, f ∉ Δ → σ e = σ f → e = f
  external : ∀ i, i ∉ verts C → deg E i ≤ deg M i + deg G i

namespace Voyage
variable {σ : Finset α → Finset α} {Δ : Family α} (h : Voyage O E Q M C G A σ Δ)
include h

lemma line (hp : Packing P) (he : e ∈ links E (native E (verts C) P)) :
    e ∈ E \ C ∧ (e ∉ Δ → σ e ∈ (M \ A) \ total P) := by
  have hd := native_disj E (verts C) P
  obtain ⟨ha,hb,hc⟩ := mem_links.mp he
  obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp hc
  have hn : i ∉ verts C := Finset.disjoint_left.mp hd hj
  have hs : e ∈ E \ C := Finset.mem_sdiff.mpr ⟨ha,fun hh => hn (subset_verts hh hi)⟩
  refine ⟨hs,fun hx => Finset.mem_sdiff.mpr ⟨h.map _ hs hx,fun hh => ?_⟩⟩
  have hsr := hp.inherited (native_filter E (verts C) P) hh
    (Finset.not_disjoint_iff.mpr ⟨i,h.lift _ hs hx i hi hn,hj⟩)
  exact hb ((h.pure _ hs hx (native_sub _ _ _ hsr)) ▸ hsr)

lemma slots (hp : Packing P) :
    assignments E (native E (verts C) P) ≤ (((M \ A) \ total P).card + Δ.card) - 1 := by
  let N := native E (verts C) P
  rcases N.eq_empty_or_nonempty with hn|hn
  · change assignments E N ≤ _
    simp [hn,assignments]
  have hp' : Packing N := hp.mono (native_filter ..)
  have hi : Inside E N := fun _ hb => Finset.ssubset_of_subset_of_ssubset (mem_native.mp hb).2 h.cut
  have hc := hp'.strict (c:=seats E) hi h.fromOld.piece hn
    (fun _ hb => (seats_spec (hp'.piece _ hb) E).2.2)
  change assignments E N < _ at hc
  have ha : (links E N \ Δ).card ≤ ((M \ A) \ total P).card := by
    refine Finset.card_le_card_of_injOn σ ?_ ?_
    · intro e he
      obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
      exact (h.line hp he).2 hn
    intro e he f hf hh
    obtain ⟨he,he'⟩ := Finset.mem_sdiff.mp he
    obtain ⟨hf,hf'⟩ := Finset.mem_sdiff.mp hf
    exact h.inject e (h.line hp he).1 he' f (h.line hp hf).1 hf' hh
  have hb : (links E N).card ≤ (links E N \ Δ).card + Δ.card :=
    Finset.card_le_card_sdiff_add_card
  change assignments E N ≤ _
  omega

lemma outside (hd : Disjoint I (verts C)) :
    (pos E I).card ≤ (pos M I).card + (pos G I).card := by
  rw [pos_right,pos_right,pos_right,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => h.external i (Finset.disjoint_left.mp hd hi)

lemma rate (hs : D ⊆ del E (verts C)) (hu : D ⊆ M) (hp : Piece D) (hg : Good O D) :
    debit Q M G C D ≤ 3 * seats E D := by
  have he : bill Q D = bill O D := by
    refine Finset.sum_congr rfl (fun e he => ?_)
    simp [fee,h.hold e (hs he)]
  have hp' : pot Q D = pot O D := by unfold pot potOn;rw [he]
  have hb := h.fromOld.thirds (Finset.ssubset_of_subset_of_ssubset hs h.cut) hp hg
  have hd := (verts_del_disjoint E (verts C)).mono_left (verts_mono hs)
  have hq := h.outside hd
  have := pos_diff (hs.trans h.cut.1) (verts D)
  have := pos_diff hu (verts D)
  unfold debit tally outer
  rw [Finset.sdiff_eq_self_of_disjoint hd]
  unfold ports at hb
  omega

end Voyage
end Liu757

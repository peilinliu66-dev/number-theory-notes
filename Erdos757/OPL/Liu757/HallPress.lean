module

public import OPL.Liu757.NipGain

@[expose] public section

/-!
# Exact Hall pressure when a missing row is absent from the native links
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace Voyage
variable {C : Family α} {σ : Finset α → Finset α} {Δ : Family α} (h : Voyage O E Q M C G A σ Δ)
include h

lemma missed (hp : Packing P) (_he : e ∈ Δ) (hnl : e ∉ links E (native E (verts C) P)) :
    assignments E (native E (verts C) P) ≤ (((M \ A) \ total P).card + (Δ.erase e).card) - 1 := by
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
  have hb : (links E N).card ≤ (links E N \ Δ).card + (Δ.erase e).card := by
    have hs : links E N ⊆ (links E N \ Δ) ∪ (Δ.erase e) := by
      intro g hg
      by_cases hq : g ∈ Δ
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun hh => hnl (hh ▸ hg),hq⟩)
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hg,hq⟩)
    exact (Finset.card_le_card hs).trans (Finset.card_union_le ..)
  change assignments E N ≤ _
  omega

end Voyage
end Liu757

module

public import OPL.Liu757.CircuitPin
public import OPL.Liu757.RimCertificate

@[expose] public section

/-!
# Essential vertices and the corrected marked-edge test
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma rowless (hs : H ⊆ E ∩ O) (hv : v ∉ verts H) :
    H ⊆ del E {v} ∩ O := by
  intro e he
  obtain ⟨he',ho⟩ := Finset.mem_inter.mp (hs he)
  refine Finset.mem_inter.mpr ⟨mem_del.mpr ⟨he',?_⟩,ho⟩
  exact Finset.disjoint_singleton_right.mpr (fun hh => hv (subset_verts he hh))

lemma embed_vertex {β : Type*} {φ : β → α} {R₀ : Family β}
    (hv : v ∈ verts (R₀.image (Finset.image φ))) : ∃ i, φ i = v := by
  obtain ⟨e,he,hv⟩ := mem_verts.mp hv
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv
  exact ⟨i,hi⟩

lemma f7_essential {φ : Fin 7 → α} (hi : Function.Injective φ)
    (hs : embeds f7 φ (E ∩ O)) (ha : Admiss O (del E {v})) : ∃ i, φ i = v := by
  apply embed_vertex (R₀:=f7)
  by_contra hn
  exact f7_iff.mp ha.ordinary.f7 φ hi (rowless hs hn)

lemma q8_essential {φ : Fin 8 → α} (hi : Function.Injective φ)
    (hs : embeds q8 φ (E ∩ O)) (ha : Admiss O (del E {v})) : ∃ i, φ i = v := by
  apply embed_vertex (R₀:=q8)
  by_contra hn
  exact q8_iff.mp ha.ordinary.q8 φ hi (rowless hs hn)

lemma GapCircuit.essential (hc : GapCircuit (E ∩ O) C)
    (ha : Admiss O (del E {v})) : v ∈ verts C := by
  by_contra hn
  have := ha.ordinary.gap _ (rowless hc.sub hn) hc.ne
  have := hc.low
  omega

namespace Glow
variable (h : Glow O E Q Z)
include h

lemma obstruction :
    (∃ φ : Fin 7 → α, Function.Injective φ ∧ embeds f7 φ (E ∩ O)) ∨
    (∃ φ : Fin 8 → α, Function.Injective φ ∧ embeds q8 φ (E ∩ O)) ∨
    (∃ C, GapCircuit (E ∩ O) C) := by
  by_contra! hn
  apply h.obstructed
  refine ⟨h.lin,f7_iff.mpr hn.1,q8_iff.mpr hn.2.1,?_⟩
  by_contra hn'
  obtain ⟨C,hc⟩ := extract_circuit hn'
  exact hn.2.2 C hc

lemma split_or_hub (ha : Admiss O (del E {v})) (hc : deg E v = 3) :
    Wick O E Q Z v ∨ ∃ φ : Fin 7 → α, Function.Injective φ ∧ embeds f7 φ (E ∩ O) ∧ φ 0 = v := by
  rcases h.obstruction with ⟨φ,hi,hs⟩|⟨φ,hi,hs⟩|⟨C,ht⟩
  · obtain ⟨i,rfl⟩ := f7_essential hi hs ha
    by_cases h0 : i = 0
    · exact Or.inr ⟨φ,hi,hs,by rw [h0]⟩
    exact Or.inl (h.wick hc ha (f7_planted hi (show embeds f7 φ E from
      Finset.Subset.trans hs Finset.inter_subset_left) i h0))
  · obtain ⟨i,rfl⟩ := q8_essential hi hs ha
    exact Or.inl (h.wick hc ha (q8_planted hi (show embeds q8 φ E from
      Finset.Subset.trans hs Finset.inter_subset_left) i))
  exact Or.inl (h.wick hc ha (ht.planted Finset.inter_subset_left h.lin (ht.essential ha) hc.le))

/-- Corrected Lemma 10: a cubic essential point on a low off-pair must be the hub
of an ordinary F. The hub case cannot be dismissed by deleting its centre. -/
theorem marked_test (hv : v ∈ Z) (hc : deg E v = 3) (he : e ∈ fan E v)
    (h2 : ∀ x ∈ e, x ≠ v → deg E x = 2) :
    ∃ φ : Fin 7 → α, Function.Injective φ ∧ embeds f7 φ (E ∩ O) ∧ φ 0 = v :=
  (h.split_or_hub (h.cover hv) hc).resolve_left (fun hw => hw.marked_test he h2)

end Glow
end Liu757

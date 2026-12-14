module

public import OPL.Liu757.Mounted

@[expose] public section

/-!
# The seven-row union cannot have a distinguished edge
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


variable {β : Type*} [DecidableEq β] {R₀ T₀ : Family β} {s₀ : Finset β} {φ : β → α}


def rimA : Fin 7 → Fin 8 := (fun i => match i.val with | 0 => 4 | 1 => 0 | 2 => 2 | 3 => 5 | 4 => 6 | 5 => 7 | _ => 3)
def rimB : Fin 7 → Fin 8 := (fun i => match i.val with | 0 => 2 | 1 => 0 | 2 => 4 | 3 => 1 | 4 => 7 | 5 => 6 | _ => 3)
def rimC : Fin 7 → Fin 8 := (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 6 | 3 => 2 | 4 => 4 | 5 => 7 | _ => 5)

lemma printed_mem (hi : Function.Injective φ) (hs : s₀.image φ ∈ printRows φ R₀) :
    s₀ ∈ R₀ := by
  obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hs
  exact Finset.image_injective hi he ▸ ht

theorem Glow.no_seven (h : Glow O E Q Z) (φ : Fin 8 → α) (hi : Function.Injective φ)
    (hs : printRows φ sevenU ⊆ E ∩ O) : False := by
  have hq : Figure O E (printRows φ q8) := ⟨Or.inr ⟨φ,hi,rfl⟩,
    (Finset.image_subset_image (show q8 ⊆ sevenU from Finset.subset_insert ..)).trans hs⟩
  have hz := hq.mark h
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
  have hit : ∀ ψ : Fin 7 → Fin 8, Function.Injective ψ → printRows ψ f7 ⊆ sevenU →
      e ∈ printRows ψ f7 := by
    intro ψ hj hp
    have hk : Figure O E (printRows φ (printRows ψ f7)) :=
      ⟨Or.inl ⟨φ ∘ ψ,hi.comp hj,print_comp ..⟩,(Finset.image_subset_image hp).trans hs⟩
    exact printed_mem hi (hk.mark h)
  have none : ∀ e ∈ q8, e ∈ printRows rimA f7 → e ∈ printRows rimB f7 →
      e ∉ printRows rimC f7 := by decide +kernel
  exact none e he (hit rimA (by decide +kernel) (by decide +kernel))
    (hit rimB (by decide +kernel) (by decide +kernel))
    (hit rimC (by decide +kernel) (by decide +kernel))

lemma Feud.plus_two (h : Feud O E Q Z (printRows φ R₀) B) (hi : Function.Injective φ)
    (hfull : ∀ i, i ∈ verts R₀)
    (hc : (printRows φ R₀ ∪ B).card = (printRows φ R₀).card + 2)
    (hb : B.card = (printRows φ R₀).card)
    {γ : Type*} [DecidableEq γ] (T₀ : Family γ) (L : List (γ → Option β)) (hc1 : coveredPairs R₀ T₀ L)
    (ha : cleanMap L) :
    ∃ η : γ → α, Function.Injective η ∧ printRows φ R₀ ∪ B = printRows η T₀ := by
  obtain ⟨ζ,hζ,s,hs,t,ht,hp,hm⟩ := h.mount hi hfull hc hb
  obtain ⟨ψ,hψ,he⟩ := hc1 s hs t ht hp
  rw [he,print_comp] at hm
  exact ⟨_,hζ.comp (ha _ hψ),hm⟩

lemma Feud.plus_one (h : Feud O E Q Z A B) (hc : (A ∪ B).card = A.card + 1) :
    False := by
  obtain ⟨hs,e,he,hes,hc'⟩ := h.one hc
  have hav := h.left.toAvatar
  rcases hav with ⟨φ,hi,rfl⟩|⟨φ,hi,rfl⟩
  · rw [print_card hi] at hs
    exact (by decide : f7.card ≠ 6) hs
  rw [verts_print] at hes
  obtain ⟨s,hsub,rfl⟩ := name_pre hes
  have ht := h.lin.card3 _ (h.right.sub (Finset.mem_sdiff.mp he).1)
  rw [Finset.card_image_of_injective _ hi] at ht
  have hm := h.loose hi he (Finset.Subset.refl _) hsub ht
  have hr : printRows φ (insert s q8) ⊆ E ∩ O := by
    rw [show printRows φ (insert s q8) = insert (s.image φ) (printRows φ q8) from Finset.image_insert ..,←hc']
    exact h.circ.sub
  rcases singleQ s hm with hcase|hcase
  · rw [hcase] at hr
    exact h.no_seven φ hi hr
  rw [hcase,print_comp] at hr
  exact h.no_seven _ (hi.comp (by decide +kernel)) hr

end Liu757

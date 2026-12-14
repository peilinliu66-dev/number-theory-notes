module

public import OPL.Liu757.Rotation

@[expose] public section

/-!
# A guarded Q has exactly six arms
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


variable {β : Type*} [DecidableEq β] {R₀ T₀ : Family β} {s₀ : Finset β} {φ : β → α}


lemma reject_static (hi : Function.Injective φ)
    (h : Piece (printRows φ R₀)) (t : Finset β) (he : s₀ ∈ R₀)
    (hc : IsTransversal R₀ t) (hb : ∀ s ∈ (verts R₀).powerset,
      (∀ e ∈ R₀.erase s₀, (e ∩ s).Nonempty) → t.card ≤ s.card) : False := by
  have hs := tau_le (print_hit φ hc)
  rw [Finset.card_image_of_injective _ hi] at hs
  obtain ⟨T,hT,ht,_⟩ := h.crit.saving h.clean (Finset.mem_image_of_mem (Finset.image φ) he)
  have hsub := hT.sub.trans (verts_mono (Finset.erase_subset _ _))
  rw [verts_print] at hsub
  obtain ⟨s,hv,rfl⟩ := name_pre hsub
  have hh : IsTransversal (R₀.erase s₀) s := by
    refine hit_print hi (hT.1.mono ?_)
    intro e he
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hne,hg⟩ := Finset.mem_erase.mp hg
    exact Finset.mem_erase.mpr ⟨(Finset.image_injective hi).ne hne,Finset.mem_image_of_mem _ hg⟩
  have := hb s (Finset.mem_powerset.mpr hv) hh
  rw [Finset.card_image_of_injective _ hi] at ht
  omega

def pin8 (φ : Fin 8 → α) (i : Fin 6) := φ (rim8 i)

lemma Wheel.rim_both (h : Wheel O E Q Z A) (hx : x ∈ endsC A) :
    ∃ e, Pendant (E \ A) e x ∧ e ∈ E ∩ O := by
  obtain ⟨e,he⟩ := h.stem hx
  have hp := (Finset.mem_sdiff.mp he.edge).1
  exact ⟨e,he,Finset.mem_inter.mpr ⟨hp,(h.calm hx).ordinary (mem_fan.mpr ⟨hp,he.tip⟩)⟩⟩

structure Gear (O E Q : Family α) (Z : Finset α) (φ : Fin 8 → α) (f : Fin 6 → Finset α) : Prop
    extends Wheel O E Q Z (printRows φ q8) where
  inj : Function.Injective φ
  ordinary : ∀ i, f i ∈ E ∩ O
  pins : ∀ i, Pendant (E \ printRows φ q8) (f i) (pin8 φ i)

variable {ρ : Fin 8 → α} {d : Fin 6 → Finset α}

lemma Glow.gear (h : Glow O E Q Z) (hi : Function.Injective ρ)
    (hs : embeds q8 ρ (E ∩ O)) : ∃ d, Gear O E Q Z ρ d := by
  have ha : Figure O E (printRows ρ q8) := ⟨Or.inr ⟨ρ,hi,rfl⟩,hs⟩
  have hne : printRows ρ q8 ≠ E := by
    intro he
    have hp := h.piece
    rw [←he] at hp
    exact reject_static hi hp (s₀:={0,1,6}) {6,7}
      (by decide +kernel) (by unfold IsTransversal;decide +kernel) (by decide +kernel)
  have hw : Wheel O E Q Z (printRows ρ q8) :=
    ⟨h,ha,ha.guarded h (Or.inl (by rw [print_card hi];decide)),hne⟩
  have hv : ∀ i : Fin 6, ∃ e, Pendant (E \ printRows ρ q8) e (pin8 ρ i) ∧ e ∈ E ∩ O :=
    fun i => hw.rim_both (by rw [ends_print hi];exact Finset.mem_image_of_mem _ (rim8_low i))
  choose f hf ho using hv
  exact ⟨f,hw,hi,ho,hf⟩


namespace Gear
variable (h : Gear O E Q Z ρ d)
include h

lemma p_inj : Function.Injective (pin8 ρ) := h.inj.comp rim8_inj

lemma extras (i : Fin 6) : d i ∈ E \ printRows ρ q8 := (h.pins i).edge

lemma attached (i : Fin 6) : pin8 ρ i ∈ d i := (h.pins i).tip

lemma low (i : Fin 6) : pin8 ρ i ∈ endsC (printRows ρ q8) := by
  rw [ends_print h.inj]
  exact Finset.mem_image_of_mem _ (rim8_low i)

lemma size3 (i : Fin 6) : (d i).card = 3 := h.lin.card3 _ (h.ordinary i)

lemma next (i : Fin 6) : d i ≠ d (i+1) := by
  intro hm
  obtain ⟨hne,e,he,hi,hj⟩ := qnext i
  have ht := Finset.mem_image_of_mem (Finset.image ρ) he
  have hq := linear_eq h.lin (h.ordinary i) (h.base.sub ht)
    (h.attached i) (Finset.mem_image_of_mem ρ hi)
    (show pin8 ρ (i+1) ∈ d i by rw [hm];exact h.attached _) (Finset.mem_image_of_mem _ hj)
    (h.inj.ne hne)
  exact (Finset.mem_sdiff.mp (h.extras i)).2 (hq.symm ▸ ht)


lemma force (i : Fin 6) (he : d i = d (i+2) ∨ d i = d (i+3)) :
    d (i+1) = d (i+1+2) := by
  obtain ⟨hi,hs,h0,h1,h2,h3⟩ := rotates i
  have heq : printRows (ρ ∘ spin i) q8 = printRows ρ q8 := by rw [←print_comp,hs]
  have hw : Wheel O E Q Z (printRows (ρ ∘ spin i) q8) := by rw [heq];exact h.toWheel
  have hn : (3:Fin 8) ∈ endsC q8 := by decide +kernel
  rw [show i + 1 + 2 = i + 3 from by simp [add_assoc]]
  rcases he with he|he
  · apply hw.signal (h.inj.comp hi) stepQ (e:=d i) _ _ _ _ hn
    · rw [heq,Function.comp_apply,h0]; exact h.pins _
    · rw [heq,Function.comp_apply,h2,he];exact h.pins _
    · rw [heq,Function.comp_apply,h1];exact h.pins _
    rw [heq,Function.comp_apply,h3];exact h.pins _
  apply hw.signal (h.inj.comp hi) acrossQ (e:=d i) _ _ _ _ hn
  · rw [heq,Function.comp_apply,h0]; exact h.pins _
  · rw [heq,Function.comp_apply,h3,he];exact h.pins _
  · rw [heq,Function.comp_apply,h1];exact h.pins _
  rw [heq,Function.comp_apply,h3];exact h.pins _

end Gear
end Liu757

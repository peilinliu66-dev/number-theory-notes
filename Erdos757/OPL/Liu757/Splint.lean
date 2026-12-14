module

public import OPL.Liu757.Wheel

@[expose] public section

/-!
# Saving at one rim point forces two other arms to coincide
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


variable {β : Type*} [DecidableEq β] {R₀ T₀ : Family β} {s₀ : Finset β} {φ : β → α}


variable {p q r₀ t : β}

def Pivot (R : Family β) (p q r₀ t : β) : Prop :=
  ∀ s ∈ (verts R).powerset, t ∈ s → r₀ ∉ s → (∀ e ∈ R, (e ∩ s).Nonempty) →
    ∃ u ∈ (endsC R).powerset, u.card ≤ s.card ∧ r₀ ∈ u ∧
      (∀ e ∈ R, (e ∩ u).Nonempty) ∧
      (∀ j ∈ endsC R, j ∈ s → j ≠ p → j ≠ q → j ∈ u) ∧
      (p ∈ s ∨ q ∈ s → p ∈ u ∨ q ∈ u)

set_option synthInstance.maxSize 2048 in
instance (R : Family β) (p q r₀ t : β) : Decidable (Pivot R p q r₀ t) := by
  unfold Pivot;infer_instance

lemma Wheel.signal (h : Wheel O E Q Z (printRows φ R₀)) (hi : Function.Injective φ)
    (hp : Pivot R₀ p q r₀ t)
    (h₁ : Pendant (E \ printRows φ R₀) e (φ p))
    (h₂ : Pendant (E \ printRows φ R₀) e (φ q))
    (h₃ : Pendant (E \ printRows φ R₀) f (φ r₀))
    (h₄ : Pendant (E \ printRows φ R₀) g (φ t))
    (ht : t ∈ endsC R₀) : f = g := by
  by_contra hn
  have hnf : φ t ∉ f := fun ht => hn (h₄.only h₃.edge ht)
  have hv : φ t ∈ endsC (printRows φ R₀) := by rw [ends_print hi];exact Finset.mem_image_of_mem _ ht
  obtain ⟨T,hT,hc,hd,ht'⟩ := h.saving hv (Finset.mem_sdiff.mp h₃.edge).1 hnf
  let A := printRows φ R₀
  obtain ⟨s,hs,hm⟩ := name_pre (φ:=φ) (s₀:=verts R₀) (e:=T ∩ verts A)
    (by rw [←verts_print];exact Finset.inter_subset_right)
  have hts : t ∈ s := by
    have hh : φ t ∈ s.image φ := by
      rw [←hm];exact Finset.mem_inter.mpr ⟨ht',(mem_endsC.mp hv).1⟩
    simpa [Finset.mem_image,hi.eq_iff] using hh
  have hrs : r₀ ∉ s := by
    intro hr
    have hh := Finset.mem_image_of_mem φ hr
    rw [←hm] at hh
    exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hh).1 h₃.tip
  have hs' : IsTransversal R₀ s := by
    refine hit_print hi ?_
    rw [←hm]
    intro d hd
    have hne : d ≠ f := fun hh => (Finset.mem_sdiff.mp h₃.edge).2 (hh ▸ hd)
    obtain ⟨x,hx⟩ := hT.1 d (Finset.mem_erase.mpr ⟨hne,h.base.inside hd⟩)
    obtain ⟨hxd,hx⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨hxd,Finset.mem_inter.mpr ⟨hx,subset_verts hd hxd⟩⟩⟩
  obtain ⟨u,_,hu,hr,hu',hfix,hkeep⟩ := hp _ (Finset.mem_powerset.mpr hs) hts hrs hs'
  have hcov : IsTransversal E (u.image φ ∪ (T \ verts A)) := by
    intro d hde
    by_cases hda : d ∈ A
    · obtain ⟨x,hx⟩ := print_hit φ (show IsTransversal R₀ u from hu') d hda
      obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
      exact ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_union_left _ hx'⟩⟩
    by_cases hne : d = f
    · subst d
      exact ⟨φ r₀,Finset.mem_inter.mpr ⟨h₃.tip,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr)⟩⟩
    obtain ⟨x,hx⟩ := hT.1 d (Finset.mem_erase.mpr ⟨hne,hde⟩)
    obtain ⟨hxd,hxt⟩ := Finset.mem_inter.mp hx
    by_cases hxa : x ∈ verts A
    · have hj := (h.rim (Finset.mem_sdiff.mpr ⟨hde,hda⟩) hxd hxa).1
      have hxs : x ∈ s.image φ := by rw [←hm];exact Finset.mem_inter.mpr ⟨hxt,hxa⟩
      obtain ⟨j,hjs,rfl⟩ := Finset.mem_image.mp hxs
      rw [ends_print hi] at hj
      have htj : j ∈ endsC R₀ := by simpa [Finset.mem_image,hi.eq_iff] using hj
      by_cases hpair : j = p ∨ j = q
      · have heq : d = e := by
          rcases hpair with rfl|rfl
          · exact h₁.only (Finset.mem_sdiff.mpr ⟨hde,hda⟩) hxd
          exact h₂.only (Finset.mem_sdiff.mpr ⟨hde,hda⟩) hxd
        subst d
        rcases hkeep (hpair.imp (fun (he : j = p) => he ▸ hjs) (fun (he : j = q) => he ▸ hjs)) with hpu|hqu
        · exact ⟨φ p,Finset.mem_inter.mpr ⟨h₁.tip,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hpu)⟩⟩
        exact ⟨φ q,Finset.mem_inter.mpr ⟨h₂.tip,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hqu)⟩⟩
      obtain ⟨hnp,hnq⟩ := not_or.mp hpair
      exact ⟨_,Finset.mem_inter.mpr ⟨hxd,Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (hfix j htj hjs hnp hnq))⟩⟩
    exact ⟨x,Finset.mem_inter.mpr ⟨hxd,Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxt,hxa⟩)⟩⟩
  have hb := (tau_le hcov).trans (Finset.card_union_le ..)
  have hk := Finset.card_sdiff_add_card_inter T (verts A)
  rw [hm,Finset.card_image_of_injective _ hi] at hk
  rw [Finset.card_image_of_injective _ hi] at hb
  omega

end Liu757

module

public import OPL.Liu757.Distant
public import OPL.Liu757.RailCert

@[expose] public section

/-!
# Detecting a gap circuit or genuine forbidden copy in a failed merge
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


structure Hazard (H D : Family α) : Prop where
  sub : D ⊆ H
  ne : D.Nonempty
  bad : (verts D).card ≤ D.card + 1 ∨ Avatar D
  deg2 : ∀ i ∈ verts D, 2 ≤ deg D i

lemma hazard (hl : IsL3 H) (hn : ¬ InQ H) : ∃ D, Hazard H D := by
  by_cases hs : Sparse H
  · by_contra! he
    apply hn
    apply InQ.build hl
    intro D hd hne
    exact ⟨hs D hd hne,fun hh =>
      he D ⟨hd,hne,.inr hh,fun _ hi => (hh.degree hi).1⟩⟩
  obtain ⟨D,hd⟩ := extract_circuit hs
  exact ⟨D,hd.sub,hd.ne,.inl hd.low,fun _ hi => hd.degree hl hi⟩

namespace Hazard
variable (h : Hazard H D)
include h

lemma touch (he : e ∈ D) (hi : i ∈ e) : ∃ g ∈ D, i ∈ g ∧ g ≠ e := by
  obtain ⟨g,hg,hn⟩ := Finset.exists_mem_ne (h.deg2 _ (subset_verts he hi)) e
  exact ⟨_,(Finset.mem_filter.mp hg).1,(Finset.mem_filter.mp hg).2,hn⟩

lemma avoid (ha : InQ A) : ¬ D ⊆ A := by
  intro hs
  obtain ⟨hw,hv⟩ := ha.secure hs h.ne
  have := h.bad.resolve_right hv
  omega

lemma press (he : e ∈ D) (hi : i ∈ e)
    (hn : ∀ g ∈ H, i ∈ g → g = e ∨ g = f) : f ∈ D := by
  obtain ⟨g,hg,hv,hh⟩ := h.touch he hi
  exact ((hn g (h.sub hg) hv).resolve_left hh) ▸ hg

lemma exact (he : e ∈ D) (hi : i ∈ e)
    (hn : ∀ g ∈ H, i ∈ g → g = e ∨ g = f) : deg D i = 2 := by
  apply le_antisymm _ (h.deg2 _ (subset_verts he hi))
  have hs : D.filter (i ∈ ·) ⊆ {e,f} := by
    intro g hg
    obtain ⟨hg,hi⟩ := Finset.mem_filter.mp hg
    simp only [Finset.mem_insert,Finset.mem_singleton];exact hn g (h.sub hg) hi
  exact (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton]))

lemma nonleaf (hp : Pendant H e x) : e ∉ D := by
  intro he
  obtain ⟨g,hg,hv,hh⟩ := h.touch he hp.tip
  exact hh (hp.only (h.sub hg) hv)

lemma shrink (hs : D ⊆ A) : Hazard A D := ⟨hs,h.ne,h.bad,h.deg2⟩

end Hazard

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 3000

lemma rails_touch : ∀ e ∈ f7, (∀ i ∈ e, deg f7 i = 2) →
    ∀ f ∈ f7, ¬ Disjoint e f → ∀ g ∈ f7, ¬ Disjoint e g → ¬ Disjoint f g := by
  simp only [Finset.not_disjoint_iff];decide +kernel

lemma Avatar.beam (h : Avatar D) (he : e ∈ D) (hl : ∀ i ∈ e, deg D i = 2)
    (hf : f ∈ D) (hx : x ∈ e) (hf' : x ∈ f) (hg : g ∈ D) (hy : y ∈ e) (hg' : y ∈ g) :
    ¬ Disjoint f g := by
  have hk := (h.rail he hl).1
  rcases h with ⟨φ,hφ,rfl⟩|⟨φ,hφ,rfl⟩
  · obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hg
    have hr : ∀ i ∈ A, deg f7 i = 2 := by
      intro i hi
      rw [← print_deg hφ];exact hl _ (Finset.mem_image_of_mem _ hi)
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l,hl',rfl⟩ := Finset.mem_image.mp hy
    have hf'' := (Finset.mem_image_of_mem _ (show j ∈ B from by
      simpa only [Finset.mem_image,hφ.eq_iff,exists_eq_right] using hf') : φ j ∈ B.image φ)
    simp only [Finset.mem_image,hφ.eq_iff,exists_eq_right] at hf'' hg'
    obtain ⟨u,hu,hv⟩ := Finset.not_disjoint_iff.mp
      (rails_touch A hA hr B hB (Finset.not_disjoint_iff.mpr ⟨j,hj,hf''⟩) C hC
        (Finset.not_disjoint_iff.mpr ⟨l,hl',hg'⟩))
    exact Finset.not_disjoint_iff.mpr ⟨_, Finset.mem_image_of_mem _ hu,Finset.mem_image_of_mem _ hv⟩
  rw [print_card hφ] at hk
  exact (show q8.card ≠ 5 by decide) hk |>.elim
end Liu757

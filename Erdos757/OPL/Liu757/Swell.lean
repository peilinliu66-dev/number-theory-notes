module

public import OPL.Liu757.Current

@[expose] public section

/-!
# Every disjoint ordinary identification must fail admissibility
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

namespace Arms
variable (h : Arms d e f)
include h

lemma identify (hs : ∀ g ∈ d.land, d.close g ≠ d.top)
    (ha : d.close e ≠ d.close f) : Smooth d := by
  refine ⟨?_,hs,?_⟩
  · intro g hg hx hv
    exact h.diff ((h.first.only hg hx).symm.trans (h.second.only hg hv))
  intro l hl m hm he
  by_cases ht : d.t ∈ l
  · have hv := h.second.only hl ht
    rw [hv] at he ⊢
    by_cases hu : d.t ∈ m
    · exact (h.second.only hm hu).symm
    have hi : d.point ∈ m := by
      have hm' := he ▸ h.ysin
      rw [close,collapse,fuse_same hu] at hm';exact hm'
    exact (ha ((congrArg d.close (h.first.only hm hi)).symm.trans he.symm)).elim
  by_cases hu : d.t ∈ m
  · have hv := h.second.only hm hu
    rw [hv] at he ⊢
    have hi : d.point ∈ l := by
      have hm' := he.symm ▸ h.ysin
      rw [close,collapse,fuse_same ht] at hm';exact hm'
    exact (ha ((congrArg d.close (h.first.only hl hi)).symm.trans he)).elim
  rw [close,close,collapse,fuse_same ht,fuse_same hu] at he
  exact he

lemma smooth (hw : d.secure) (hd : Disjoint e f) : Smooth d := by
  apply h.identify
  · intro g hg hh
    obtain ⟨v,hv,hn⟩ := shore hw hg
    have h1 : v ∈ d.top := hh ▸ d.into hv (fun he => hn (by subst v;exact d.loc 4))
    exact hn (d.internal (subset_verts (Finset.mem_insert_self ..) h1))
  intro hh
  obtain ⟨v,hv,hn⟩ := shore hw h.first.edge
  have h1 : v ∈ d.close f := hh ▸ d.into hv (fun he => hn (by subst v;exact d.loc 4))
  exact Finset.disjoint_left.mp hd hv (d.fetch h1 (fun he => hn (by subst v;exact d.loc 1)))

lemma stop (hw : d.secure) (hd : Disjoint e f) : ¬ Admiss d.seam d.deck := by
  intro ha
  have hs := h.smooth hw hd
  exact h.tall_outer hs ha (hs.few hw ha)
    (high_shore hw h.first.edge h.first.tip (d.loc 1)).2
    (high_shore hw h.second.edge h.second.tip (d.loc 4)).2
end Arms
end Dock
end Liu757

module

public import OPL.Liu757.Raft

@[expose] public section

/-!
# The full component and smoothness bounds including nonordinary arms
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Quay
variable (d : Quay α)

variable [Infinite α] {h i j : Fin 7}
attribute [local irreducible] f7

lemma draft (ha : d.dock.Arms e f) : Dock.Smooth d.dock := by
  apply ha.identify
  · intro g hg ht
    have h₃ := d.dock.fetch (show d.dock.ρ 3 ∈ d.dock.close g by rw [ht];simp [Dock.top])
      (d.dock.nodup (by decide))
    have h₂ := d.dock.fetch (show d.dock.ρ 2 ∈ d.dock.close g by rw [ht];simp [Dock.top])
      (d.dock.nodup (by decide))
    exact d.apartActors d.twoYes (by decide : (3:Fin 7) ≠ 2) hg h₃ h₂
  intro hh
  have he := (Finset.mem_inter.mp (d.ctx.enclosed
    (d.isBlue ha.first.edge ha.first.tip d.oneYes))).2
  obtain ⟨v,hv,hn⟩ := d.dock.no_land_inside ha.first.edge he
  have h1 : v ∈ d.dock.close f :=
    hh ▸ d.dock.into hv (fun he => hn (by subst v;exact d.dock.loc 4))
  exact Finset.disjoint_left.mp (d.distance ha) hv
    (d.dock.fetch h1 (fun he => hn (by subst v;exact d.dock.loc 1)))

lemma few (h : Dock.Smooth d.dock) (ha : Admiss d.dock.seam d.dock.deck) :
    d.dock.Few := by
  intro P hp
  have hb : d.dock.Berthed P := by
    refine ⟨hp,?_⟩
    intro e he
    exact (h.vault ha).connected_rows hp rfl _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
      (.inl (h.new _ he))
  have hl : d.dock.foot ∈ total P := Vault.lost_eq.mp ((h.vault ha).muster hp).1
  obtain ⟨D,hd,hf⟩ := mem_total.mp hl
  obtain ⟨h1,h3⟩ := d.atHull hb hd hf
  have hx : ∀ F ∈ P.erase D, d.dock.ρ 2 ∈ verts F := by
    intro F he
    obtain ⟨hn,hp'⟩ := Finset.mem_erase.mp he
    obtain ⟨x,hx,hr⟩ := hb.reaches hp'
    have hu := Finset.disjoint_left.mp (hp.disj hp' hd hn) hx
    rcases Finset.mem_union.mp hr with ht|ht
    · simp only [Dock.top,Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · exact (hu h1).elim
      · exact hx
      exact (hu h3).elim
    exact (hu (subset_verts hf ht)).elim
  have hc := Finset.card_erase_add_one hd
  by_cases ht : d.dock.top ∈ total P
  · have ht' := hp.toPacking.used hd ht h1 (show d.dock.ρ 1 ∈ d.dock.top by simp [Dock.top])
    have hz : P.erase D = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro F hg
      obtain ⟨hn,hj⟩ := Finset.mem_erase.mp hg
      exact Finset.disjoint_left.mp (hp.disj hj hd hn) (hx F hg)
        (subset_verts ht' (by simp [Dock.top]))
    rw [hz,Finset.card_empty] at hc;omega
  have hA : d.dock.Anchor.a P = 1 := Vault.lost_one.mpr ht
  have hu : (P.erase D).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro F hf G hg
    by_contra hn
    exact Finset.disjoint_left.mp (hp.disj (Finset.mem_erase.mp hf).2 (Finset.mem_erase.mp hg).2 hn)
      (hx F hf) (hx G hg)
  omega

end Quay
end Liu757

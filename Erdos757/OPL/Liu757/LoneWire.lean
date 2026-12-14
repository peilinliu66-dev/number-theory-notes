module

public import OPL.Liu757.Pilots

@[expose] public section

/-!
# A chosen double leaves four single arms
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

def BareAt (d : Dock α) (i : Fin 7) : Prop :=
  ∀ g ∈ d.land, d.ρ i ∈ g → ∀ j, d.ρ j ∈ g → j = i

structure Lone (d : Dock α) (r s : Fin 7) : Prop where
  safe : d.secure
  first : d.Coarm r s
  second : d.Coarm s r
  singles : ∀ i, i ≠ r → i ≠ s → d.BareAt i

lemma avoid_stud {i : Fin 7} (hw : d.secure) (h₁ : i ≠ 1) (h₄ : i ≠ 4)
    (he : e ∈ d.land) (hi : d.ρ i ∈ e) (hx : d.ρ 1 ∈ e) (hy : d.ρ 4 ∈ e) : False := by
  have hl := d.src.lin.card3 _ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp he).1,
    (high_shore hw he hi (d.loc _)).1⟩)
  have hs : e = {d.ρ i,d.ρ 1,d.ρ 4} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hi
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)))
    rw [hl,Finset.card_eq_three.mpr ⟨_,_,_,d.nodup h₁,d.nodup h₄,d.nodup
      (show (1:Fin 7) ≠ 4 by decide),rfl⟩]
  obtain ⟨v,hv,hn⟩ := shore hw he
  rw [hs] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl <;> exact hn (d.loc _)

lemma solitary (hw : d.secure) (ha : d.Coarm 1 4) : d.Lone 1 4 := by
  have hb := reverse (by decide) (by decide) ha
  refine ⟨hw,ha,hb,?_⟩
  intro i h₁ h₄ e he hi j hj
  by_contra hn
  have hi0 : i ≠ 0 := by rintro rfl;exact d.no_hub he hi
  have hj0 : j ≠ 0 := by rintro rfl;exact d.no_hub he hj
  have hj1 : j ≠ 1 := by
    rintro rfl;exact avoid_stud hw h₁ h₄ he hi hj (ha _ he hj)
  have hj4 : j ≠ 4 := by
    rintro rfl;exact avoid_stud hw h₁ h₄ he hi (hb _ he hj) hj
  have hf := faces hw hi0 (Ne.symm hn) (partners hi0 he hi hj)
  have ht : ∀ i j : Fin 7, i ≠ 0 → i ≠ 1 → i ≠ 4 → j ≠ 0 → j ≠ 1 → j ≠ 4 →
      Facing i j → (i=2 ∧ j=3) ∨ (i=2 ∧ j=5) ∨ (i=3 ∧ j=6) ∨
        (j=2 ∧ i=3) ∨ (j=2 ∧ i=5) ∨ (j=3 ∧ i=6) := by
    unfold Facing f7; decide +kernel
  rcases ht i j hi0 h₁ h₄ hj0 hj1 hj4 hf with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact no_cross hw ha (partners hi0 he hi hj)
  · exact paired_02 hw ha (partners hi0 he hi hj)
  · exact no_third hw ha (partners hi0 he hi hj)
  · exact no_cross hw ha (partners hj0 he hj hi)
  · exact paired_02 hw ha (partners hj0 he hj hi)
  exact no_third hw ha (partners hj0 he hj hi)

lemma Lone.turn {a b : Fin 7} (h : d.Lone a b) : d.Lone b a :=
  ⟨h.safe,h.second,h.first,fun i hi hj => h.singles i hj hi⟩

lemma Lone.pilot_at {a b r s : Fin 7} (h : d.Lone a b)
    (k : Fin 12) (ha : (pilot k).π r = a) (hb : (pilot k).π s = b) :
    (d.rekey (pilot k)).Lone r s := by
  subst a;subst b
  refine ⟨rekey_secure h.safe _,(d.co_pilot ..).mpr h.first,(d.co_pilot ..).mpr h.second,?_⟩
  intro i hi hj g hg hx j hy
  rw [rekey_land] at hg
  exact (pilot k).inj (h.singles _ ((pilot k).inj.ne hi) ((pilot k).inj.ne hj) _ hg hx _ hy)

lemma BareAt.avoid {i j : Fin 7} (h : d.BareAt i) (hn : j ≠ i) (he : e ∈ d.land) (hi : d.ρ i ∈ e) :
    d.ρ j ∉ e := fun hj => hn (h e he hi j hj)

end Dock
end Liu757

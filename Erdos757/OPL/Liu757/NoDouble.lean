module

public import OPL.Liu757.BeaconBay

@[expose] public section

/-!
# Excluding every double arm at a fully essential F
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

lemma leg_width (hw : d.secure) (π : Fin 7 → Finset α) (S : Finset (Fin 7))
    (hp : ∀ k ∈ S, d.Leg k (π k)) (hs : ∀ k ∈ S, π k ⊆ U) :
    (S.card : ℤ) ≤ railRank d.board U + 1 := by
  let χ (i : Fin 7) := insert (d.ρ i) (π i)
  have hi : Set.InjOn χ (S : Set (Fin 7)) := by
    intro i hi j hj he
    by_contra hn
    exact (hp i hi).dif (hp j hj) hn he
  have hn : S.image χ ⊆ d.wires := by
    intro g hg
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hg
    exact mem_inc.mpr ⟨(hp _ hi).arm.edge,
      Finset.not_disjoint_iff.mpr ⟨_,Finset.mem_insert_self ..,d.loc i⟩⟩
  have hb : verts (S.image χ) ⊆ verts d.core ∪ U := by
    intro x hx
    obtain ⟨g,hg,hx⟩ := mem_verts.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hg
    rcases Finset.mem_insert.mp hx with hh|hh
    · exact Finset.mem_union_left _ (hh.symm ▸ d.loc i)
    exact Finset.mem_union_right _ (hs i hi hh)
  have := width hw hn hb
  rwa [Finset.card_image_of_injOn hi] at this

lemma Lone.rate (h : d.Lone 1 6) (hu : d.Leg 2 U) (hv : d.Leg 3 V) (ht : d.Leg 4 T) :
    railRank d.board (U ∪ V ∪ T) ≤ 2 := by
  obtain ⟨e,he⟩ := d.root (show (1:Fin 7) ≠ 0 by decide)
  obtain ⟨D,hd⟩ := tide h.safe (h.outer_arms he ht.arm) (h.outer he ht.arm) hu.bare hv.bare
  exact hd.compressed h hu hv ht

lemma Lone.impossible (h : d.Lone 1 6) : False := by
  obtain ⟨U,hu⟩ := leg_of (show (2:Fin 7) ≠ 0 by decide) (h.singles 2 (by decide) (by decide)) h.safe
  obtain ⟨V,hv⟩ := leg_of (show (3:Fin 7) ≠ 0 by decide) (h.singles 3 (by decide) (by decide)) h.safe
  obtain ⟨T,ht⟩ := leg_of (show (4:Fin 7) ≠ 0 by decide) (h.singles 4 (by decide) (by decide)) h.safe
  obtain ⟨W,hw⟩ := leg_of (show (5:Fin 7) ≠ 0 by decide) (h.singles 5 (by decide) (by decide)) h.safe
  have h' : (d.rekey (pilot 11)).Lone 1 6 := h.turn.pilot_at 11 rfl rfl
  have ha := h.rate hu hv ht
  have hb0 := h'.rate (hw.shift rfl) (ht.shift rfl) (hv.shift rfl)
  have hr : (d.rekey (pilot 11)).board = d.board := by
    unfold board sand;rw [rekey_core];rfl
  rw [hr] at hb0
  let a := U ∪ V ∪ T
  let b := W ∪ T ∪ V
  have hcap := rail_submod d.board a b
  have hfloor : 2 ≤ railRank d.board (a ∩ b) :=
    (rail_pair d.board_fair hv.two).ge.trans (rail_mono _ (by
      intro i hi;simp only [a,b,Finset.mem_inter,Finset.mem_union];tauto))
  have hwide : 4 ≤ railRank d.board (a ∪ b) + 1 := by
    let π : Fin 7 → Finset α := fun i => if i = 2 then U else if i = 3 then V else if i = 4 then T else W
    let S : Finset (Fin 7) := {2,3,4,5}
    have hc : (S.card : ℤ) = 4 := by decide
    rw [← hc]
    apply leg_width h.safe π S
    · intro i hi
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl
      · exact hu
      · exact hv
      · exact ht
      exact hw
    intro i hi j hj
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> simp [π] at hj <;>
      simp only [a,b,Finset.mem_union] <;> tauto
  unfold a b at *
  omega

lemma not_paired (hw : d.secure) (ha : d.Coarm 1 4) : False := by
  have h := solitary hw ha
  have h' : (d.rekey (pilot 1)).Lone 1 6 := h.pilot_at 1 rfl rfl
  exact h'.impossible

lemma separate (hw : d.secure) : d.Single := by
  by_contra hn
  obtain ⟨k,hk⟩ := pick_double hw hn
  exact not_paired (rekey_secure hw _) hk

end Dock
end Liu757

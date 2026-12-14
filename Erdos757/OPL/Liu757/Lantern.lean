module

public import OPL.Liu757.Pontoon

@[expose] public section

/-!
# Premises for the six-way merge table, including the nonessential case
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

def Stopped (d : Dock α) : Prop := ∀ p : Compass, ∀ e f,
  Arms (d.rekey p) e f → Disjoint e f ∧ ∃ D, TideMark (d.rekey p) D

lemma impasse (hw : d.secure) : d.Stopped := by
  intro p e f ha
  have hs := rekey_secure hw p
  have h' := separate hs
  have hc := h'.opposite hs ha
  exact ⟨hc,tide hs ha hc (h'.bare _) (h'.bare _)⟩

lemma six_of (hw : d.secure) : ∃ U V W T I Z, d.SixLegs U V W T I Z := by
  have hs := separate hw
  obtain ⟨U,h0⟩ := leg_of (show (1 : Fin 7) ≠ 0 by decide) (hs.bare _) hw
  obtain ⟨V,h1⟩ := leg_of (show (4 : Fin 7) ≠ 0 by decide) (hs.bare _) hw
  obtain ⟨W,h2⟩ := leg_of (show (5 : Fin 7) ≠ 0 by decide) (hs.bare _) hw
  obtain ⟨T,h3⟩ := leg_of (show (2 : Fin 7) ≠ 0 by decide) (hs.bare _) hw
  obtain ⟨I,h4⟩ := leg_of (show (3 : Fin 7) ≠ 0 by decide) (hs.bare _) hw
  obtain ⟨Z,h5⟩ := leg_of (show (6 : Fin 7) ≠ 0 by decide) (hs.bare _) hw
  exact ⟨U,V,W,T,I,Z,h0,h1,h2,h3,h4,h5,wire_tag hw⟩

namespace SixLegs
variable (h : d.SixLegs U V W T I Z)

lemma spin {p : Compass} (h1 : p.π 1 = 4) (h4 : p.π 4 = 5)
    (h5 : p.π 5 = 2) (h2 : p.π 2 = 3) (h3 : p.π 3 = 6) (h6 : p.π 6 = 1)
    (h : d.SixLegs U V W T I Z) : (d.rekey p).SixLegs V W T I Z U := by
  refine ⟨h.a1.shift h1,h.a2.shift h4,h.a3.shift h5,h.a4.shift h2,h.a5.shift h3,h.a0.shift h6,?_⟩
  unfold crowd; rw [rekey_core];exact h.tag

lemma merge (hs : d.Stopped) (p : Compass) {U V : Finset α}
    (h0 : (d.rekey p).Leg 1 U) (h1 : (d.rekey p).Leg 4 V) :
    Disjoint U V ∧ ∃ D, TideMark (d.rekey p) D := by
  obtain ⟨hd,hh⟩ := hs p _ _ ⟨h0.arm,h1.arm,h0.dif h1 (by decide)⟩
  exact ⟨hd.mono (Finset.subset_insert ..) (Finset.subset_insert ..),hh⟩

lemma test (hs : d.Stopped) (p : Compass) {U T I V : Finset α}
    (h0 : (d.rekey p).Leg 1 U) (h1 : (d.rekey p).Leg 4 V)
    (ht : (d.rekey p).Leg 2 T) (hi : (d.rekey p).Leg 3 I)
    (hd : Disjoint T I) : Crossed d.board U T I V := by
  obtain ⟨h₁,D,hD⟩ := merge hs p h0 h1
  rw [← rekey_board d p]
  exact hD.crossed ⟨h0,ht,hi,h1,h₁,hd⟩

lemma diff {i j : Fin 7} {U V : Finset α}
    (hu : d.Leg i U) (hv : d.Leg j V) (hn : i ≠ j) (ht : d.crowd ⊆ d.E ∩ d.O) : U ≠ V := by
  have ma := ht (show insert (d.ρ i) U ∈ d.crowd from mem_inc.mpr
    ⟨(Finset.mem_sdiff.mp hu.arm.edge).1,Finset.not_disjoint_iff.mpr
      ⟨_,hu.arm.tip,d.loc i⟩⟩)
  have mb := ht (show insert (d.ρ j) V ∈ d.crowd from mem_inc.mpr
    ⟨(Finset.mem_sdiff.mp hv.arm.edge).1,Finset.not_disjoint_iff.mpr
      ⟨_,hv.arm.tip,d.loc j⟩⟩)
  have hm := d.src.lin.linear _ ma _ mb (hu.dif hv hn)
  intro hh
  have hb := Finset.card_le_card (show U ⊆ insert (d.ρ i) U ∩ insert (d.ρ j) V from
    Finset.subset_inter (Finset.subset_insert ..) (hh.symm ▸ Finset.subset_insert _ _))
  have := hu.two;omega

include h in
theorem gauge (hs : d.Stopped) : GaugeRing d.board U V W T I Z := by
  have d0 := (merge hs (pilot 0) (h.a0.shift rfl) (h.a1.shift rfl)).1
  have d1 := (merge hs (pilot 2) (h.a1.shift rfl) (h.a2.shift rfl)).1
  have d2 := (merge hs (pilot 4) (h.a2.shift rfl) (h.a3.shift rfl)).1
  have d3 := (merge hs (pilot 6) (h.a3.shift rfl) (h.a4.shift rfl)).1
  have d4 := (merge hs (pilot 8) (h.a4.shift rfl) (h.a5.shift rfl)).1
  have d5 := (merge hs (pilot 10) (h.a5.shift rfl) (h.a0.shift rfl)).1
  exact ⟨d.board_fair,h.available,
    h.a0.two,h.a1.two,h.a2.two,h.a3.two,h.a4.two,h.a5.two,
    diff h.a0 h.a2 (by decide) h.tag,
    diff h.a1 h.a3 (by decide) h.tag,
    diff h.a2 h.a4 (by decide) h.tag,
    diff h.a3 h.a5 (by decide) h.tag,
    diff h.a4 h.a0 (by decide) h.tag,
    diff h.a5 h.a1 (by decide) h.tag,
    d0,d1,d2,d3,d4,d5,
    test hs (pilot 0) (h.a0.shift rfl) (h.a1.shift rfl)
      (h.a3.shift rfl) (h.a4.shift rfl) d3,
    test hs (pilot 2) (h.a1.shift rfl) (h.a2.shift rfl)
      (h.a4.shift rfl) (h.a5.shift rfl) d4,
    test hs (pilot 4) (h.a2.shift rfl) (h.a3.shift rfl)
      (h.a5.shift rfl) (h.a0.shift rfl) d5,
    test hs (pilot 6) (h.a3.shift rfl) (h.a4.shift rfl)
      (h.a0.shift rfl) (h.a1.shift rfl) d0,
    test hs (pilot 8) (h.a4.shift rfl) (h.a5.shift rfl)
      (h.a1.shift rfl) (h.a2.shift rfl) d1,
    test hs (pilot 10) (h.a5.shift rfl) (h.a0.shift rfl)
      (h.a2.shift rfl) (h.a3.shift rfl) d2,
    diff h.a0 h.a3 (by decide) h.tag,
    diff h.a1 h.a4 (by decide) h.tag,
    diff h.a2 h.a5 (by decide) h.tag,
    diff h.a3 h.a0 (by decide) h.tag,
    diff h.a4 h.a1 (by decide) h.tag,
    diff h.a5 h.a2 (by decide) h.tag⟩

end SixLegs
end Dock
end Liu757

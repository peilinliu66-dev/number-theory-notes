module

public import OPL.Liu757.Seven
public import OPL.Liu757.Redundant

@[expose] public section

/-!
# The intersection theorem for all embedded copies of F and Q
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Feud
variable (h : Feud O E Q Z A B)
include h

lemma two_above : (A ∪ B).card = A.card + 2 := by
  have := h.bigger
  have := h.lines
  by_contra hn
  exact h.plus_one (by omega)

theorem impossible : False := by
  have ha := h.two_above
  have hb := h.flip.two_above
  rw [Finset.union_comm] at hb
  have heq : B.card = A.card := by omega
  have hc := h.left.toAvatar
  rcases hc with ⟨φ,hi,rfl⟩|⟨φ,hi,rfl⟩
  · obtain ⟨g,hg,hm⟩ := h.plus_two hi (by decide +kernel) ha heq sevenU pairF listF injF
    exact h.no_seven g hg (hm ▸ h.circ.sub)
  obtain ⟨g,hg,hm⟩ := h.plus_two hi (by decide +kernel) ha heq eightK pairQ listQ injQ
  refine exclude_salvage h.piece hg hm h.union_in ?_ (by decide +kernel) rescue
  intro x hx
  have := h.cubic hx
  by_cases hc : deg (printRows φ q8 ∪ B) x = 3
  · exact Or.inl (hc.trans (h.locked hx hc).symm)
  exact Or.inr (by omega)

end Feud

theorem Figure.common (h : Figure O E A) (b : Figure O E B) (w : Glow O E Q Z)
    (hne : A ≠ B) : CommonRow Z A B :=
  (h.span b w hne).resolve_right (fun hc => Feud.impossible ⟨w,h,b,hne,hc⟩)

lemma Figure.shared_low (h : Figure O E A) (b : Figure O E B) (w : Glow O E Q Z)
    (hne : A ≠ B) : (∀ x ∈ Z, deg A x = 2) ∧ A.card = 5 ∧ 4 ≤ (Inc A Z).card :=
  h.rail w (h.common b w hne) b.inside
    (fun _ hx => (b.degree (subset_verts (b.mark w) hx)).1)

lemma Figure.loose_circuit (h : Figure O E A) (w : Glow O E Q Z)
    (hc : GapCircuit (E ∩ O) C) (hn : ¬A ⊆ C) :
    (∀ x ∈ Z, deg A x = 2) ∧ A.card = 5 ∧ 4 ≤ (Inc A Z).card :=
  h.rail w ((h.meet w hc).resolve_left hn) (hc.sub.trans Finset.inter_subset_left)
    (fun _ hx => hc.degree w.lin (subset_verts (w.distinguished hc) hx))

lemma Figure.guarded (h : Figure O E A) (w : Glow O E Q Z)
    (hh : A.card = 6 ∨ ∃ x ∈ Z, deg A x = 3) : Guarded O E A := by
  intro x hx
  have hs : del E {x} ∩ O ⊆ E ∩ O := Finset.inter_subset_inter
    (del_subset ..) (Finset.Subset.refl O)
  have negate : ∀ D ⊆ del E {x} ∩ O, Avatar D → False := by
    intro D hd ha
    have hr : Figure O E D := ⟨ha,hd.trans hs⟩
    by_cases hn : A = D
    · exact not_del E x (verts_mono (hd.trans Finset.inter_subset_left) (hn ▸ hx))
    obtain ⟨hl,he,_⟩ := h.shared_low hr w hn
    rcases hh with hh|⟨x,hx,hh⟩
    · omega
    have := hl _ hx;omega
  refine ⟨w.piece.clean.mono (del_subset ..),fun _ hg => w.admiss.size _ (del_subset _ _ hg),
    w.lin.mono hs,f7_iff.mpr ?_,q8_iff.mpr ?_,?_⟩
  · exact fun φ hi hh => negate (printRows φ f7) hh (Or.inl ⟨φ,hi,rfl⟩)
  · exact fun φ hi hh => negate (printRows φ q8) hh (Or.inr ⟨φ,hi,rfl⟩)
  by_contra hn
  obtain ⟨C,hc⟩ := extract_circuit hn
  have hna : ¬A ⊆ C := fun ha => not_del E x
    (verts_mono (ha.trans (hc.sub.trans Finset.inter_subset_left)) hx)
  obtain ⟨hl,he,_⟩ := h.loose_circuit w (hc.mono hs) hna
  rcases hh with hh|⟨x,hx,hh⟩
  · omega
  have := hl _ hx;omega

end Liu757

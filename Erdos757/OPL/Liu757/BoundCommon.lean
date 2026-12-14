module

public import OPL.Liu757.Shared

@[expose] public section

/-!
# All vertices common to the captured obstructions are guarded
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma gone_deg (hx : x ∉ verts A) : deg A x = 0 := by
  have hh : fan A x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he =>
    hx (subset_verts (mem_fan.mp he).1 (mem_fan.mp he).2)
  have hc := Finset.card_eq_zero.mpr hh
  rwa [fan,inc_singleton] at hc

namespace Feud
variable (h : Feud O E Q Z A B)
include h


lemma guard (hx : x ∈ verts (A ∪ B)) (hf : ∀ D, Figure O E D → x ∈ verts D) :
    Admiss O (del E {x}) := by
  have hs : del E {x} ∩ O ⊆ E ∩ O := Finset.inter_subset_inter
    (del_subset ..) (Finset.Subset.refl O)
  have neg : ∀ D ⊆ del E {x} ∩ O, Avatar D → False := fun D hd ha =>
    not_del E x (verts_mono (hd.trans Finset.inter_subset_left) (hf D ⟨ha,hd.trans hs⟩))
  refine ⟨h.piece.clean.mono (del_subset ..),fun _ hg => h.admiss.size _ (del_subset _ _ hg),
    h.lin.mono hs,f7_iff.mpr ?_,q8_iff.mpr ?_,?_⟩
  · exact fun φ hi hh => neg (printRows φ f7) hh (Or.inl ⟨φ,hi,rfl⟩)
  · exact fun φ hi hh => neg (printRows φ q8) hh (Or.inr ⟨φ,hi,rfl⟩)
  by_contra hn
  obtain ⟨D,hd⟩ := extract_circuit hn
  have hh := h.unique h.circ (hd.mono hs)
  exact not_del E x (verts_mono (hd.sub.trans Finset.inter_subset_left) (hh ▸ hx))

lemma essential (hx : x ∈ verts (A ∪ B)) (hf : ∀ D, Figure O E D → x ∈ verts D) :
    deg E x ≤ 3 := h.small (verts_mono h.union_in hx) (h.guard hx hf)

lemma forced (g : Figure O E D) (hx : x ∉ verts D) (hd : 4 ≤ deg (A ∪ B) x) :
    A ∩ D = {Z} := by
  have hlo := gone_deg hx
  have hu : deg A x ≤ 3 := by
    by_cases ht : x ∈ verts A
    · exact (h.left.degree ht).2
    rw [gone_deg ht];decide
  have hk : A ∪ D ≠ A ∪ B := by
    intro he
    have := deg_add_inter A D x
    rw [he] at this;omega
  by_cases hne : A = D
  · subst D
    have ha := deg_add_inter A B x
    have hb : deg B x ≤ 3 := by
      by_cases ht : x ∈ verts B
      · exact (h.right.degree ht).2
      rw [gone_deg ht];decide
    omega
  rcases h.left.span g h.toGlow hne with he|he
  · exact he.1
  exact False.elim (hk (h.unique he h.circ))

lemma cubic (hx : x ∈ verts (A ∪ B)) : deg (A ∪ B) x ≤ 3 := by
  by_contra! hd
  have hf : ∀ D, Figure O E D → x ∈ verts D := by
    intro D g
    by_contra hn
    have hl := h.forced g hn hd
    have hr := h.flip.forced g hn (by rwa [Finset.union_comm])
    have hs : D ⊆ {Z} := by
      intro e he
      rcases Finset.mem_union.mp (h.captive g he) with he'|he'
      · rw [←hl];exact Finset.mem_inter.mpr ⟨he',he⟩
      rw [←hr];exact Finset.mem_inter.mpr ⟨he',he⟩
    have hc := Finset.card_le_card hs
    rw [Finset.card_singleton] at hc
    have := g.size
    omega
  exact hd.not_ge ((deg_subset h.union_in x).trans (h.essential hx hf))

lemma contact (hx : x ∈ verts A) (_hy : x ∈ verts B) :
    deg A x + deg B x ≤ deg (A ∩ B) x + 3 := by
  have := h.cubic (verts_mono Finset.subset_union_left hx)
  have := deg_add_inter A B x
  omega

lemma flat : verts (A ∩ B) = verts A ∩ verts B := by
  refine Finset.Subset.antisymm
    (Finset.subset_inter (verts_mono Finset.inter_subset_left) (verts_mono Finset.inter_subset_right)) ?_
  intro x hx
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hx
  have := h.contact ha hb
  have := h.left.degree ha
  have := h.right.degree hb
  have ht : 0 < (fan (A ∩ B) x).card := by rw [fan,inc_singleton];omega
  obtain ⟨e,he⟩ := Finset.card_pos.mp ht
  exact subset_verts (mem_fan.mp he).1 (mem_fan.mp he).2

end Feud
end Liu757

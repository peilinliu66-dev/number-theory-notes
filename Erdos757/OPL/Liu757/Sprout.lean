module

public import OPL.Liu757.Ribbon

@[expose] public section

/-!
# Every vertex of the circuit has total degree three
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Ribbon
variable (h : Ribbon O E Q Z C)
include h


lemma sub : C ⊆ E := h.circ.sub.trans Finset.inter_subset_left
lemma ord : C ⊆ O := h.circ.sub.trans Finset.inter_subset_right
lemma linear : IsL3 C := h.lin.mono h.circ.sub
lemma exact : (verts C).card = C.card + 1 := h.circ.low.antisymm (h.gap h.circ.sub h.circ.ne)
lemma low (hx : x ∈ verts C) : 2 ≤ deg C x := h.circ.degree h.lin hx

lemma guarded : Guarded O E C := by
  intro x hx
  have hs : del E {x} ∩ O ⊆ E ∩ O := Finset.inter_subset_inter
    (del_subset ..) (Finset.Subset.refl O)
  refine ⟨h.piece.clean.mono (del_subset ..),fun _ hg => h.admiss.size _ (del_subset _ _ hg),
    h.lin.mono hs,h.fclear.mono hs,q8_iff.mpr (fun φ hi hh => q8_iff.mp h.qclear φ hi (Finset.Subset.trans hh hs)),?_⟩
  by_contra hn
  obtain ⟨D,hd⟩ := extract_circuit hn
  have hh := h.unique h.circ (hd.mono hs)
  apply not_del E x
  exact verts_mono (hd.sub.trans Finset.inter_subset_left) (hh ▸ hx)

lemma bounded (hx : x ∈ verts C) : deg E x ≤ 3 :=
  h.small (verts_mono h.sub hx) (h.guarded _ hx)
lemma c_bounded (hx : x ∈ verts C) : deg C x ≤ 3 :=
  (deg_subset h.sub _).trans (h.bounded hx)
lemma planted (hx : x ∈ verts C) : Planted E x C :=
  h.circ.planted Finset.inter_subset_left h.lin hx (h.bounded hx)

lemma anchor : ∃ x ∈ verts C, deg C x = 3 := by
  by_contra! hn
  have hw := l3_weight h.linear
  rw [Finset.sum_const_nat (show ∀ x ∈ verts C, deg C x = 2 from fun x hx => by
    have := h.low hx;have := h.c_bounded hx;have := hn x hx;omega)] at hw
  obtain ⟨e,he⟩ := h.circ.ne
  have hz := h.linear.card3 e he
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
  have := h.low (subset_verts he hx)
  have := l3_fan_bound h.linear (subset_verts he hx)
  have := h.exact
  omega

lemma size : 7 ≤ (verts C).card := by
  obtain ⟨x,hx,hd⟩ := h.anchor
  have := l3_fan_bound h.linear hx
  omega

lemma total_degree (hx : x ∈ verts C) : deg E x = 3 := by
  obtain ⟨y,hy,hd⟩ := h.anchor
  have h0 := deg_subset h.sub y
  have h1 := h.bounded hy
  apply h.circ.connected.spread (fun x => deg E x = 3) hy hx _ (by omega)
  intro e he i hi hh j hj
  by_cases hn : j = i
  · exact hn ▸ hh
  have hu := subset_verts he hi
  have hp := h.planted hu
  have hm := (h.wick hh (h.guarded i hu) hp).calm hp h.circ.sub h.guarded (.inr h.fclear)
  exact (h.bounded (subset_verts he hj)).antisymm
    (hm.away (mem_fan.mpr ⟨h.sub he,hi⟩) hj hn)

lemma calm (hx : x ∈ verts C) : Calmed O E Q Z x :=
  (h.wick (h.total_degree hx) (h.guarded _ hx) (h.planted hx)).calm
    (h.planted hx) h.circ.sub h.guarded (.inr h.fclear)

end Ribbon

def endsC (C : Family α) : Finset α := (verts C).filter fun i => deg C i = 2

lemma mem_endsC : i ∈ endsC C ↔ i ∈ verts C ∧ deg C i = 2 := Finset.mem_filter

lemma Ribbon.three (h : Ribbon O E Q Z C) : (endsC C).card = 3 := by
  have hh : ∑ x ∈ verts C, (deg C x + if deg C x = 2 then 1 else 0) = (verts C).card * 3 := by
    apply Finset.sum_const_nat
    intro x hx
    have := h.low hx
    have := h.c_bounded hx
    split <;> omega
  rw [Finset.sum_add_distrib,l3_weight h.linear,←Finset.sum_filter,Finset.sum_const,
    smul_eq_mul,Nat.mul_one] at hh
  have := h.exact
  unfold endsC
  omega

end Liu757

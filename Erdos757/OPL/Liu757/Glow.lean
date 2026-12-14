module

public import OPL.Liu757.Independent

@[expose] public section

/-!
# Unmarking one triple without assuming admissibility of the enlarged ordinary family
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}

/-- Q labels before, O labels after unmarking the distinguished edge Z. -/
structure Glow (O E Q : Family α) (Z : Finset α) : Prop extends Risk Q E where
  mark : Z ∈ E
  red : Z ∉ Q
  triple : Z.card = 3
  lin : IsL3 (E ∩ O)
  turn : O = insert Z Q

lemma Dart.glow (h : Dart O E e x y z f g T) :
    Glow (insert T (O ∩ del E e)) (del E e ∪ {T}) (O ∩ del E e) T :=
  ⟨h.risk,by simp,h.red,h.triple,h.linear,rfl⟩

namespace Glow
variable (h : Glow O E Q Z)
include h

lemma tagged (hi : I ∈ O) (hn : I ≠ Z) : I ∈ Q := by
  rw [h.turn] at hi
  exact (Finset.mem_insert.mp hi).resolve_left hn

lemma original : Sharp Q E := h.toRisk.strict_marked h.mark h.red

lemma in_rows (ha : a.On O E) (hh : (pos E a.int).card ≤ 18) : Z ∈ a.rows := by
  by_contra hn
  have he : a.On Q E := by
    intro f hf
    obtain ⟨he,ho⟩ := Finset.mem_inter.mp (ha hf)
    exact Finset.mem_inter.mpr ⟨he,h.tagged ho (by rintro rfl;contradiction)⟩
  have := h.original.strict he.fits
  omega

lemma four (ha : a.On O E) (hz : Z ∈ a.rows) :
    τ (del E a.int) + 4 ≤ τ E := by
  have hs : 6 ≤ (Inc E a.int).card := a.six ▸ Finset.card_le_card ha.contacts
  have hn : a.int.Nonempty := Finset.card_pos.mp (by rw [a.seven];decide)
  have hp := h.toChallenge.pin_fee ha.inside hn (Layout.empty Q E) (by simp [verts]) ha.fits.four hs
  rw [a.seven,excess,h.zero,score,Finset.sum_empty] at hp
  have hh := Finset.sum_erase_add _ (fee Q) (ha.contacts hz)
  rw [fee_mark h.triple h.red] at hh
  have hv := Finset.card_erase_add_one (ha.contacts hz)
  have hl := bill_lower Q ((Inc E a.int).erase Z)
  have := h.cost
  have := ha.fits.inc
  unfold bill at hp hl
  omega

lemma deep (ha : a.On O E) (hz : Z ∈ a.rows) : 18 ≤ (pos E a.int).card := by
  by_contra! hn
  have ht := ha.drop (by unfold credit;omega) h.piece
  have := h.four ha hz
  omega

end Glow
end Liu757

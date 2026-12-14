module

public import OPL.Liu757.TallShips

@[expose] public section

/-!
# The numerical inequality for the three reductions, with the unrounded slot count
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace Fleet
variable (p : Fleet α)
open Dock
attribute [local irreducible] f7


variable {n : Fin 7} {Δ : Family α}

def gone (M : Family α) (P : Collection α) := (M \ {p.d.top}) \ total P

noncomputable def allowance (n : Fin 7) (P : Collection α) :=
  assignments (p.ramp n) (native (p.ramp n) (verts p.d.core) P)

def rips (M : Family α) (P : Collection α) := (verts M \ verts (total P)).card

lemma vacantCount (ht : p.d.top ∈ M) (P : Collection α) :
    (M \ total P).card = (p.gone M P).card + p.emptyTip P := by
  have heq : p.gone M P = (M \ total P).erase p.d.top := by
    ext f; simp [gone];tauto
  rw [heq]
  by_cases hh : p.d.top ∈ total P
  · simp [emptyTip,hh]
  rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨ht,hh⟩)]
  have := Finset.card_pos.mpr (show (M \ total P).Nonempty from
    ⟨_,Finset.mem_sdiff.mpr ⟨ht,hh⟩⟩)
  rw [emptyTip,ite_eq_right hh]
  omega

def sailing (Q M G Δ : Family α) (n : Fin 7) :=
  Voyage p.d.O (p.ramp n) Q M p.d.core G {p.d.top} p.d.close Δ

lemma guards (hn : n = 5 ∨ n = 6) (hs : D ⊆ del (p.ramp n) (verts p.d.core))
    (hd : Piece D) : Good p.d.O D := by
  have hc := p.hw.calm (p.d.low (show n ≠ 0 by rcases hn with rfl|rfl <;> decide))
  exact hc.ih _ _ (lt_of_le_of_lt (Nat.add_le_add
    (Finset.card_le_card (verts_mono (hs.trans (del_subset ..))))
    (Finset.card_le_card (hs.trans (del_subset ..)))) (measure_lt hc.lower))
    (hc.clear.mono (hs.trans (del_subset ..))) hd

namespace March
variable {p : Fleet α} {c : ℤ} (h : p.March Q M G e f P c)
include h

lemma shorePay (hs : p.block ⊆ M) :
    12 * ((p.gone M P).card : ℤ) + 12 * p.emptyTip P + light P e ≤
    6 * (bill Q (M \ total P) : ℤ) := by
  have := p.vacantCount (hs (Finset.mem_insert_self ..)) P
  unfold light
  split
  · have := bill_lower Q (M \ total P);omega
  next hn =>
    have := bill_extra (O:=Q) (F:=M \ total P)
      (fun hh => h.red (hh (Finset.mem_sdiff.mpr ⟨hs (Finset.mem_insert_of_mem (p.marked h.mark)),hn⟩)))
    omega

lemma combined (hs : p.block ⊆ M) (hn : n = 5 ∨ n = 6) (hv : p.sailing Q M G Δ n) :
    6 * pot Q M + 6 * ((p.gone M P).card : ℤ) + 12 * rips M P ≤
      6 + 6 * (p.far P f).card + c + 3 * p.allowance n P + 2 * (pos G (verts (total P))).card := by
  have hx := h.rd.account Q G p.d.core
  have ht : (∑ D ∈ native (p.ramp n) (verts p.d.core) P, debit Q M G p.d.core D) +
      (∑ D ∈ foreign (p.ramp n) (verts p.d.core) P, debit Q M G p.d.core D) =
      ∑ D ∈ P, debit Q M G p.d.core D := Finset.sum_filter_add_sum_filter_not ..
  rw [←ht] at hx
  have hnat := Finset.sum_le_sum (s:=native (p.ramp n) (verts p.d.core) P) fun D hd =>
    Voyage.rate hv (mem_native.mp hd).2 (h.stored (mem_native.mp hd).1)
      (h.rd.piece D (mem_native.mp hd).1)
      (p.guards hn (mem_native.mp hd).2 (h.rd.piece D (mem_native.mp hd).1))
  rw [←Finset.mul_sum,←Nat.cast_sum] at hnat
  change _ ≤ 3 * (p.allowance n P : ℤ) at hnat
  have hbase : verts {p.d.top} ⊆ verts p.d.core := by simpa [verts] using p.keel
  have hpay := erasing_bound h.adm hbase P
  change _ ≤ 3 * (p.gone M P).card at hpay
  have := h.shorePay hs
  have := h.totalPrice n
  unfold rips
  omega
end March

end Fleet
end Liu757


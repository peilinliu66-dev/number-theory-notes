module

public import OPL.Liu757.KnotPatch

@[expose] public section

/-!
# Preserving the saving from exterior vertices that disappear in pruning
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

lemma Admiss.exact_norm (h : Admiss O E) (hs : F ⊆ del E U)
    (hv : Disjoint U V) (hN : Disjoint F N) (ha : ∀ e ∈ F, e ∈ Q ↔ e ∈ O) :
    4 * ((verts E).card : ℤ) - 4 * (verts (F ∪ N)).card + 2 * pot O E + 18 * ((τ (F ∪ N) : ℤ) - τ E) +
      (Inc E U).card + (del E U \ F).card + (pos E U).card + bonus O (Inc E U) ≤
      norm E Q (F ∪ N) V + mass Q N V := by
  have hb := h.removed hs hv
  have hm := mass_add Q V hN
  rw [mass_agree ha V] at hm
  unfold norm pot potOn
  unfold mass at *
  omega

lemma Amend.full_ledger (ha : Amend O E Q M U) (hr : Reduces M P) (hA : Layout O E A) (haE : Admiss O E)
    (hu : verts A ⊆ U)  :
    4 * ((verts E).card : ℤ) - 4 * (verts (total P)).card + excess O E + Liu757.score E A + 18 * ((τ M : ℤ) - τ E) +
      (Inc E U).card + (missingRows E U P).card + (pos E U).card + bonus O (Inc E U) ≤
      (∑ B ∈ P, residual E Q U B) + toll Q (newRows E U P) U := by
  let F := total P ∩ del E U
  have he : F ∪ newRows E U P = total P := by
    ext e
    simp only [F,newRows,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have hmis : del E U \ F = missingRows E U P := by
    ext e
    simp only [F,missingRows,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have hf : F ⊆ del E U := Finset.inter_subset_right
  have hd : Disjoint F (newRows E U P) := by
    exact (Finset.sdiff_disjoint (t:=total P) (s:=del E U)).symm.mono_left hf
  have hp := haE.exact_norm hf
    (Finset.sdiff_disjoint (t:=verts (total P)) (s:=U)).symm hd
    (fun _ he => ha.old _ (hf he))
  rw [he,hr.same,hmis] at hp
  rw [hr.toPacking.residual_sum,toll_as Q U (verts_mono
    (show newRows E U P ⊆ total P from Finset.sdiff_subset))]
  have hsc := ha.score hr hA hu
  unfold excess
  omega

end Liu757

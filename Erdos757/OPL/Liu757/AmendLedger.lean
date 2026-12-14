module

public import OPL.Liu757.Amend

@[expose] public section

/-!
# Exact ledger after pruning an amended family
The old cost and all retained-edge terms cancel before using any bounds
on the number or capacity of the surviving special pieces.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


def toll (Q N : Family α) (U : Finset α) : ℤ := mass Q N (verts N \ U)

lemma toll_as (Q : Family α) (U : Finset α) (hs : verts N ⊆ V) :
    toll Q N U = mass Q N (V \ U) := by
  have hk : pos N (verts N \ U) = pos N (V \ U) := by
    ext p
    simp only [mem_pos,Finset.mem_sdiff]
    exact ⟨fun ⟨h,⟨hx,hy⟩,he⟩ => ⟨h,⟨hs hx,hy⟩,he⟩,
      fun ⟨h,⟨_,hy⟩,he⟩ => ⟨h,⟨subset_verts h he,hy⟩,he⟩⟩
  rw [toll,mass,mass,hk]

lemma toll_add (Q : Family α) (U : Finset α) (hd : Disjoint F N) :
    toll Q (F ∪ N) U = toll Q F U + toll Q N U := by
  rw [toll_as Q U (verts_mono (show F ⊆ F ∪ N from Finset.subset_union_left)),
    toll_as Q U (verts_mono (show N ⊆ F ∪ N from Finset.subset_union_right)),toll,mass_add Q _ hd]

lemma toll_single (Q : Family α) (e U : Finset α) :
    toll Q {e} U = 2 * (fee Q e : ℤ) - (e \ U).card := by
  rw [toll,mass_single]
  simp [verts]

lemma toll_two (Q : Family α) (U : Finset α) (hne : e ≠ f) :
    toll Q {e,f} U = (2 * (fee Q e : ℤ) - (e \ U).card) +
      (2 * (fee Q f : ℤ) - (f \ U).card) := by
  simpa only [Finset.singleton_union,toll_single] using
    toll_add Q U (show Disjoint ({e} : Family α) {f} by simpa)

lemma Amend.feas (ha : Amend O E Q M U) (hr : Reduces M P) (hA : Layout O E A) (haE : Admiss O E)
    (hu : verts A ⊆ U) (hw : (verts M).card + U.card ≤ (verts E).card + k) :
    excess O E + Liu757.score E A + 18 * ((τ M : ℤ) - τ E) + 4 * U.card +
      (Inc E U).card + (missingRows E U P).card + (pos E U).card + bonus O (Inc E U) ≤
      (∑ B ∈ P, residual E Q U B) + 4 * k + toll Q (newRows E U P) U := by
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
  have hh : (verts (F ∪ newRows E U P)).card + U.card ≤ (verts E).card + k := by
    rw [he]
    exact (Nat.add_le_add_right (Finset.card_le_card (verts_mono hr.sub)) _).trans hw
  have hp := haE.norm_bound hf
    (Finset.sdiff_disjoint (t:=verts (total P)) (s:=U)).symm hd
    (fun _ he => ha.old _ (hf he)) hh
  rw [he,hr.same,hmis] at hp
  rw [hr.toPacking.residual_sum,toll_as Q U (verts_mono
    (show newRows E U P ⊆ total P from Finset.sdiff_subset))]
  have hsc := ha.score hr hA hu
  unfold excess
  omega

lemma Amend.flock (ha : Amend O E Q M (verts A)) (hr : Reduces M P) (hA : Flock O E A)
    (haE : Admiss O E) (hw : (verts M).card + (verts A).card ≤ (verts E).card + k) :
    excess O E + 18 * ((τ M : ℤ) - τ (del E (verts A))) +
      (Inc E (verts A)).card + (missingRows E (verts A) P).card + bonus O (Inc E (verts A)) ≤
      (∑ B ∈ P, residual E Q (verts A) B) + 8 * A.card + 4 * k +
        toll Q (newRows E (verts A) P) (verts A) := by
  have hf := ha.feas hr hA.toLayout haE (Finset.Subset.refl _) hw
  have hc := hA.bound haE.clean
  have hp := hA.position
  rw [hA.v] at hf
  omega

lemma Reduces.need (hr : Reduces M P) (hm : Clean M) (he : τ (M.erase e) < τ M) :
    e ∈ total P := by
  by_contra hnot
  have hs : total P ⊆ M.erase e := fun f hf => Finset.mem_erase.mpr
    ⟨fun heq => hnot (heq ▸ hf),hr.sub hf⟩
  have hk := (hm.mono (Finset.erase_subset ..)).tau_mono hs
  rw [hr.same] at hk
  exact he.not_ge hk

lemma Reduces.new_eq (hr : Reduces M P) (hM : M = del E U ∪ N)
    (hd : Disjoint N (del E U)) (hk : N ⊆ total P) : newRows E U P = N := by
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp he
    have hm := hr.sub hp
    rw [hM] at hm
    exact (Finset.mem_union.mp hm).resolve_left hn
  · intro e he
    exact Finset.mem_sdiff.mpr ⟨hk he,Finset.disjoint_left.mp hd he⟩

lemma Reduces.special (hr : Reduces M P) (hN : newRows E U P = N)
    (hc : ∀ e ∈ N, ∀ f ∈ N, ¬Disjoint e f) :
    (foreign E U P).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro B hb C hc'
  obtain ⟨hb,hb'⟩ := mem_foreign.mp hb
  obtain ⟨hc',hcc⟩ := mem_foreign.mp hc'
  obtain ⟨e,he,he'⟩ := Finset.not_subset.mp hb'
  obtain ⟨f,hf,hf'⟩ := Finset.not_subset.mp hcc
  have heN : e ∈ N := hN ▸ (show e ∈ newRows E U P from
    Finset.mem_sdiff.mpr ⟨sub_total hb he,he'⟩)
  have hfN : f ∈ N := hN ▸ (show f ∈ newRows E U P from
    Finset.mem_sdiff.mpr ⟨sub_total hc' hf,hf'⟩)
  by_contra hne
  exact hc _ heN _ hfN ((hr.disj hb hc' hne).mono (subset_verts he) (subset_verts hf))

end Liu757

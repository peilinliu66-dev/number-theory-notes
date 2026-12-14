module

public import OPL.Liu757.Gear

@[expose] public section

/-!
# Pairwise distinctness of all six arms without a partition search
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {ρ : Fin 8 → α} {d : Fin 6 → Finset α}

attribute [local irreducible] q8
namespace Gear
variable (h : Gear O E Q Z ρ d)
include h


lemma no_shared (i : Fin 6) (hh : d i = d (i+2) ∨ d i = d (i+3)) : False := by
  have hd : ∀ j, d j = d (j+2) :=
    cycle6 (P:=fun j => d j = d (j+2)) (fun j hj => h.force j (Or.inl hj)) (i+1) (h.force i hh)
  have h0 : d 0 = d 2 := hd 0
  have h1 : d 1 = d 3 := hd 1
  have h2 : d 2 = d 4 := hd 2
  have h3 : d 3 = d 5 := hd 3
  let A := printRows ρ q8
  have hs : ∀ j, pin8 ρ j ∈ verts A := fun j => (mem_endsC (C:=A) (i:=pin8 ρ j)).mp (Gear.low h j) |>.1
  have hdom (j : Fin 6) (h0 : d j = d (j+2)) (h2 : d (j+2) = d (j+2+2)) :
      d j ⊆ verts A := by
    let V : Finset (Fin 6) := {j,j+2,j+2+2}
    have hc : V.card = 3 := by
      exact (show ∀ j : Fin 6, ({j,j+2,j+2+2} : Finset (Fin 6)).card = 3 by decide +kernel) j
    have hh : V.image (pin8 ρ) ⊆ d j := by
      intro x hx
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
      simp only [V,Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl|rfl
      · exact h.attached _
      · rw [h0];exact h.attached _
      rw [h0,h2];exact h.attached _
    have he := Finset.eq_of_subset_of_card_le hh (by
      rw [Finset.card_image_of_injective _ h.p_inj,h.size3,hc])
    rw [←he]
    exact Finset.image_subset_iff.mpr fun j _ => hs j
  have hsub : insert (d 0) (insert (d 1) A) ⊆ E ∩ O :=
    Finset.insert_subset (h.ordinary 0) (Finset.insert_subset (h.ordinary 1) h.base.sub)
  have hgap := h.gap hsub (Finset.insert_nonempty ..)
  have hdiff : d 0 ∉ insert (d 1) A :=
    fun hh => (Finset.mem_insert.mp hh).elim (h.next 0) (Finset.mem_sdiff.mp (h.extras 0)).2
  have h1' : d 1 ∉ A := (Finset.mem_sdiff.mp (h.extras 1)).2
  rw [Finset.card_insert_of_notMem hdiff,Finset.card_insert_of_notMem h1'] at hgap
  have hvs : verts (insert (d 0) (insert (d 1) A)) ⊆ verts A := by
    intro x hx
    obtain ⟨e,he,hx⟩ := mem_verts.mp hx
    rcases Finset.mem_insert.mp he with rfl|he
    · exact hdom 0 h0 h2 hx
    rcases Finset.mem_insert.mp he with rfl|he
    · exact hdom 1 h1 h3 hx
    exact subset_verts he hx
  have hv := Finset.card_le_card hvs
  have he : (verts A).card = A.card + 2 := h.base.size.2.2
  omega

lemma different : Function.Injective d := by
  intro i j hh
  have hh' : ∀ i j : Fin 6, i = j ∨ j = i+1 ∨ j = i+2 ∨ j = i+3 ∨ i = j+1 ∨ i = j+2 :=
    by decide +kernel
  rcases hh' i j with he|rfl|rfl|rfl|rfl|rfl
  · exact he
  · exact False.elim (h.next _ hh)
  · exact False.elim (h.no_shared _ (Or.inl hh))
  · exact False.elim (h.no_shared _ (Or.inr hh))
  · exact False.elim (h.next _ hh.symm)
  exact False.elim (h.no_shared _ (Or.inl hh.symm))

lemma lone (i : Fin 6) (hx : x ∈ d i) (hv : x ∈ verts (printRows ρ q8)) :
    x = pin8 ρ i := by
  have hs := (Wheel.rim (x:=x) (e:=d i) h.toWheel (h.extras i) hx hv).1
  rw [ends_print h.inj,←rim8_exact,Finset.image_image] at hs
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hs
  change pin8 ρ j = x at hj
  subst x
  have : i = j := h.different ((h.pins j).only (h.extras i) hx)
  exact congrArg _ this.symm

end Gear
end Liu757

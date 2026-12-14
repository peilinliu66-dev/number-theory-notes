module

public import OPL.Liu757.Touch

@[expose] public section

/-!
# Every exceptional list needs a fourth incidence
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}

open Block


lemma Frame.atBase (b : Frame α) (i : Fin 9) : deg (base b.t) i ≤ deg b.rows (b.g i) := by
  let D := (base b.t).filter (fun e => i ∈ e)
  have hs : D.image (Finset.image b.g) ⊆ b.rows.filter (fun e => b.g i ∈ e) := by
    intro f hf
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hk,hi⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hk,Finset.mem_image_of_mem _ hi⟩
  have hh := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ (Finset.image_injective b.inj)] at hh
  exact hh

lemma Block.Obstruct.high {t : Fin 3} {W : Family (Fin 9)} (h : Obstruct t W) :
    4 ≤ deg (base t) 8 ∨ (3 ≤ deg (base t) 3 ∧ 3 ∈ verts W) := by
  rcases h with (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,_⟩) <;> first | exact .inl (by decide +kernel) | decide +kernel

namespace Wide

variable (h : Wide O E B F b v)
include h


theorem four : ∃ x ∈ verts E, 4 ≤ deg E x := by
  have sum (i : Fin 9) : deg (base b.t) i + deg F (b.g i) ≤ deg E (b.g i) := by
    have hh := Nat.add_le_add (b.atBase i) (Nat.le_refl (deg F (b.g i)))
    rw [←deg_union h.apart.symm] at hh
    refine hh.trans (deg_subset (Finset.union_subset (h.on.sub.trans h.sub.1) ?_) _)
    rw [h.out];exact Finset.sdiff_subset
  have good (i : Fin 9) (hk : 4 ≤ deg E (b.g i)) : ∃ x ∈ verts E, 4 ≤ deg E x := by
    have ht : 0 < (Inc E {b.g i}).card := by rw [inc_singleton];omega
    obtain ⟨e,he⟩ := Finset.card_pos.mp ht
    obtain ⟨he,hn⟩ := mem_inc.mp he
    exact ⟨_,subset_verts he (by simpa using hn),hk⟩
  rcases h.lists.high with hh|⟨hd,hx⟩
  · exact good 8 (by have := sum 8;omega)
  obtain ⟨S,hs,h3⟩ := mem_verts.mp hx
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hs
  have := deg_pos (subset_verts he (Finset.mem_filter.mp h3).2)
  exact good 3 (by have := sum 3;omega)

end Wide
end Liu757

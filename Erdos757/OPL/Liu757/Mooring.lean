module

public import OPL.Liu757.BeamLaws

@[expose] public section

/-!
# Only the upper vertex of the retained V can be charged for lost block transport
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

open Block

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
lemma corner :
    ∀ t : Fin 3, ∀ e ∈ Block.base t, ∀ i ∈ e, i ∉ interior → ∃ j ∈ e, 3 ≤ deg (Block.base t) j := by
  decide +kernel

lemma mooringPoint (hd : p.Gate D) (hb : b.On Q D) (ht : p.d.top ∈ b.rows) :
    p.d.point ∈ b.int := by
  by_contra hn
  have hx : p.d.point ∈ p.d.top := Finset.mem_insert_self ..
  obtain ⟨f,hf,hff⟩ := Finset.mem_image.mp ht
  rw [←hff] at hx
  obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp hx
  obtain ⟨i,hi,hdeg⟩ := corner b.t f hf j hj (fun hu =>
    hn (hj' ▸ (show b.g j ∈ b.int from Finset.mem_image_of_mem _ hu)))
  have hi' : b.g i ∈ p.d.top := hff ▸ Finset.mem_image_of_mem _ hi
  rw [←print_deg b.inj] at hdeg
  have hh : 3 ≤ deg D (b.g i) := hdeg.trans (deg_subset hb.sub _)
  simp only [top,Finset.mem_insert,Finset.mem_singleton] at hi'
  rcases hi' with h|h|h
  · change b.g i = p.d.point at h
    change 3 ≤ deg b.rows _ at hdeg
    rw [h] at hdeg
    have := b.once hn
    omega
  · rw [h] at hh
    have := p.low2 hd
    omega
  rw [h] at hh
  have := p.low3 hd
  omega

lemma not_intact (hb : b.On Q D) (hr : e ∉ Q) (he : e ∈ D) (hx : x ∈ e) (hi : x ∈ b.int) :
    credit D b.int ≠ 2 := by
  intro h
  have hm : e ∈ Inc D b.int := mem_inc.mpr ⟨he,Finset.not_disjoint_iff.mpr ⟨x,hx,hi⟩⟩
  rw [hb.intact h] at hm
  exact hr (Finset.mem_inter.mp (hb hm)).2


end Fleet
end Liu757

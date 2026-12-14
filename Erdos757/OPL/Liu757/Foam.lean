module

public import OPL.Liu757.Flotsam

@[expose] public section

/-!
# A pointwise budget, excluding the retained pair
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

open Vault

def spray (d : Dock α) (P : Collection α) (U V : Finset α) (i : α) : ℕ :=
  deg (d.cuts P U V) i + (if i ∈ U then 3 * lost U P else 0) +
    (if i ∈ V then 1 + lost V P else 0)

def drops (d : Dock α) (P : Collection α) (U V : Finset α) (D : Family α) : ℕ :=
  ∑ i ∈ verts D, d.spray P U V i

lemma hull_below (P : Collection α) (U V : Finset α) (i : α) :
    deg (hull P U V) i + (if i ∈ V then 1 - lost V P else 0) ≤ deg (total P) i := by
  have hs : hull P U V ⊆ total P := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  by_cases hv : V ∈ total P
  · have hh := deg_union (show Disjoint (hull P U V) {V} by simp [hull]) i
    rw [deg_single] at hh
    rw [lost_eq.mpr hv,Nat.sub_zero,←hh]
    exact deg_subset (Finset.union_subset hs (Finset.singleton_subset_iff.mpr hv)) i
  simp only [lost_one.mpr hv,Nat.sub_self,ite_self,Nat.add_zero]
  exact deg_subset hs i

lemma packed_degree (hh : Packing P) (hd : D ∈ P) (hi : i ∈ verts D) :
    deg (total P) i ≤ deg D i := by
  apply Finset.card_le_card
  intro e he
  obtain ⟨he,hx⟩ := Finset.mem_filter.mp he
  have h0 := hh.inherited (Finset.singleton_subset_iff.mpr hd) he
    (show ¬Disjoint e (verts (total {D})) by
      rw [total_singleton];exact Finset.not_disjoint_iff.mpr ⟨i,hx,hi⟩)
  rw [total_singleton] at h0
  exact Finset.mem_filter.mpr ⟨h0,hx⟩

namespace Bows
variable (h : d.Bows u x y v z)

open Vault
variable (hp : Reduces (d.sails u x y v z) P)

include h hp

lemma allowance (hd : D ∈ P) (hi : i ∈ verts D)
    (hn : i ∈ ({x,y} : Finset α) → ({x,y} : Finset α) ∉ total P) :
    deg d.E i ≤ deg D i + d.spray P {x,y} {u,v,z} i := by
  have hh := (Finset.mem_sdiff.mp (h.far (verts_mono ((sub_total hd).trans hp.sub) hi))).2
  have hc := deg_del_inc d.E (verts d.core) i
  change deg d.E i = deg d.sand i + deg d.crowd i at hc
  rw [h.countAt hh] at hc
  have hr : deg d.sand i = deg (d.cuts P {x,y} {u,v,z}) i + deg (hull P {x,y} {u,v,z}) i := by
    rw [cuts,←deg_union Finset.sdiff_disjoint,Finset.sdiff_union_of_subset (h.hull_sub hp)]
  have hl := (hull_below P {x,y} {u,v,z} i).trans (packed_degree hp.toPacking hd hi)
  have hb := lost_le ({u,v,z} : Finset α) P
  unfold spray
  by_cases hx : i ∈ ({x,y} : Finset α)
  · rw [if_pos hx] at hc ⊢
    rw [lost_one.mpr (hn hx)]
    split_ifs at hl hc ⊢ <;> omega
  rw [if_neg hx] at hc ⊢
  split_ifs at hl hc ⊢ <;> omega

lemma sumDrops :
    (∑ D ∈ P, d.drops P {x,y} {u,v,z} D) ≤ 3 * d.ashes P {x,y} {u,v,z} +
      6 * lost ({x,y} : Finset α) P + 3 * (1 + lost ({u,v,z} : Finset α) P) := by
  have boost (V : Finset α) (k : ℕ) :
      (∑ i ∈ verts (total P), if i ∈ V then k else 0) ≤ V.card * k := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card fun i hi => (Finset.mem_filter.mp hi).2)
  unfold drops
  rw [←Finset.sum_biUnion hp.disj,←total_verts]
  simp only [spray,Finset.sum_add_distrib,←pos_right]
  have hf := (d.sea.mono (show d.cuts P {x,y} {u,v,z} ⊆ d.sand from Finset.sdiff_subset)).pos_bound
    (verts (total P))
  have ha := boost {x,y} (3 * lost ({x,y} : Finset α) P)
  have hb := boost {u,v,z} (1 + lost ({u,v,z} : Finset α) P)
  rw [h.sizes.1] at ha
  rw [h.sizes.2.1] at hb
  unfold ashes
  omega

end Bows
end Dock
end Liu757

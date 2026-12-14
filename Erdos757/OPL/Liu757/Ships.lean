module

public import OPL.Liu757.Drifting

@[expose] public section

/-!
# At most one visitor per new row; slots among the remaining pieces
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

def berth (P : Collection α) (U V : Finset α) := P.filter (fun D => U ∉ D ∧ V ∉ D)
def ship (P : Collection α) (U V : Finset α) := P \ berth P U V

lemma berth_sub (P : Collection α) (U V : Finset α) : berth P U V ⊆ P := Finset.filter_subset ..
lemma hull_berth (P : Collection α) (U V : Finset α) : total (berth P U V) ⊆ hull P U V := by
  intro e he
  obtain ⟨D,hd,he'⟩ := mem_total.mp he
  obtain ⟨hd,hk,hl⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_erase.mpr ⟨by rintro rfl;exact hl he',Finset.mem_erase.mpr
    ⟨by rintro rfl;exact hk he',sub_total hd he'⟩⟩

lemma ship_le (hh : Packing P) (U V : Finset α) :
    (ship P U V).card + lost U P + lost V P ≤ 2 := by
  have hi (e : Finset α) : (P.filter fun D => e ∈ D).card + lost e P ≤ 1 := by
    by_cases he : e ∈ total P
    · rw [lost_eq.mpr he,Nat.add_zero]
      apply Finset.card_le_one.mpr
      intro B hb D hd
      obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
      obtain ⟨hd,hd'⟩ := Finset.mem_filter.mp hd
      by_contra hn
      exact Finset.disjoint_left.mp (hh.edges hb hd hn) hb' hd'
    have hz : P.filter (fun D => e ∈ D) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun D hd =>
      he (sub_total (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2)
    rw [hz,lost_one.mpr he,Finset.card_empty]
  have hs : ship P U V ⊆ (P.filter fun D => U ∈ D) ∪ (P.filter fun D => V ∈ D) := by
    intro D hd
    simp only [ship,berth,Finset.mem_sdiff,Finset.mem_union,Finset.mem_filter] at hd ⊢
    tauto
  have := (Finset.card_le_card hs).trans (Finset.card_union_le ..)
  have := hi U
  have := hi V
  omega

namespace Bows
variable (h : d.Bows u x y v z)

open Vault
variable (hp : Reduces (d.sails u x y v z) P)

include h hp

lemma shiplinks (he : e ∈ links d.E (berth P {x,y} {u,v,z})) :
    e ∈ d.cuts P {x,y} {u,v,z} ∨ (e ∈ d.wires ∧
      (0 < lost ({x,y} : Finset α) P + lost ({u,v,z} : Finset α) P)) := by
  obtain ⟨he,hh,hn⟩ := mem_links.mp he
  have h0 := fun ha => hh (hp.toPacking.inherited (berth_sub _ _ _) ha hn)
  by_cases hb : e ∈ d.sand
  · exact .inl (Finset.mem_sdiff.mpr ⟨hb,fun hr =>
      h0 (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2⟩)
  have ht := (hull_berth P {x,y} {u,v,z}).trans (h.hull_sub hp)
  obtain ⟨i,hi,hv⟩ := Finset.not_disjoint_iff.mp hn
  have ho := Finset.disjoint_left.mp (d.sea_far ht) hv
  have hw : e ∈ d.land := Finset.mem_sdiff.mpr ⟨he,fun hc => ho (subset_verts hc hi)⟩
  rw [d.wire_divide] at hw
  have hw' := (Finset.mem_union.mp hw).resolve_right hb
  refine .inr ⟨hw',?_⟩
  have hc : e ∈ d.crowd := by rw [d.wireshore];exact Finset.mem_union_right _ hw'
  have hf (g : Finset α) (hg : i ∈ g) (hno : g ∉ total (berth P {x,y} {u,v,z})) :
      lost g P = 1 :=
    lost_one.mpr fun ht => hno (hp.toPacking.inherited (berth_sub _ _ _) ht
      (Finset.not_disjoint_iff.mpr ⟨i,hg,hv⟩))
  rcases Finset.mem_union.mp (h.contacts hc hi ho) with hi|hi
  · have := hf {x,y} hi (fun hg => (Finset.mem_erase.mp
      (Finset.mem_erase.mp (hull_berth P {x,y} {u,v,z} hg)).2).1 rfl)
    omega
  have := hf {u,v,z} hi (fun hg => (Finset.mem_erase.mp (hull_berth P {x,y} {u,v,z} hg)).1 rfl)
  omega

lemma limited (hn : (berth P {x,y} {u,v,z}).Nonempty) :
    assignments d.E (berth P {x,y} {u,v,z}) < d.ashes P {x,y} {u,v,z} +
    (if 0 < lost ({x,y} : Finset α) P + lost ({u,v,z} : Finset α) P then 6 else 0) := by
  let R := berth P {x,y} {u,v,z}
  have hr : Packing R := hp.toPacking.mono (berth_sub ..)
  have hs : Inside d.E R := fun D hd =>
    lt_of_le_of_lt ((sub_total hd).trans ((hull_berth ..).trans (h.hull_sub hp))) d.cut
  have hlt := hr.strict (c:=seats d.E) hs d.src.piece hn
    (fun _ hb => (seats_spec (hr.piece _ hb) d.E).2.2)
  refine lt_of_lt_of_le hlt ?_
  split
  · have hc : links d.E R ⊆ d.cuts P {x,y} {u,v,z} ∪ d.wires :=
      fun _ he => Finset.mem_union.mpr ((h.shiplinks hp he).imp_right And.left)
    have hh := (Finset.card_le_card hc).trans (Finset.card_union_le ..)
    rw [h.wires,Finset.card_image_of_injOn h.inject] at hh
    exact hh
  next ha =>
    rw [Nat.add_zero];apply Finset.card_le_card
    exact fun _ he => (h.shiplinks hp he).resolve_right (fun hv => ha hv.2)

end Bows
end Dock
end Liu757

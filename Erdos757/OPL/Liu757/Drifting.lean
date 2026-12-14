module

public import OPL.Liu757.Foam

@[expose] public section

/-!
# The two new rows are not usable for ordinary interior labels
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

noncomputable def drift (d : Dock α) (P : Collection α) (u x y v z : α) (D : Family α) : ℤ :=
  6 * pot (d.chalk u x y v z) D - 2 * d.drops P {x,y} {u,v,z} D

namespace Bows
variable (h : d.Bows u x y v z)

open Vault
variable (hp : Reduces (d.sails u x y v z) P)

include h hp

lemma accrual (hd : D ∈ P) (hi : I ⊆ verts D)
    (hn : ∀ i ∈ I, i ∈ ({x,y} : Finset α) → ({x,y} : Finset α) ∉ total P) :
    (pos d.E I).card ≤ (pos D I).card + ∑ i ∈ I, d.spray P {x,y} {u,v,z} i := by
  rw [pos_right,pos_right,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i hh => h.allowance hp hd (hi hh) (hn i hh))

lemma clean (hd : D ∈ P) :
    D ∩ d.chalk u x y v z ⊆ d.sand ∩ d.O := by
  intro g hg
  obtain ⟨hg,ho⟩ := Finset.mem_inter.mp hg
  have hq := hp.sub (sub_total hd hg)
  simp only [chalk,Finset.mem_sdiff,sails,Finset.mem_insert,Finset.mem_singleton,Finset.mem_inter] at ho hq ⊢ 
  tauto

lemma transfer (hd : D ∈ P) (hi : Fits (d.chalk u x y v z) D I) :
    3 * credit D I ≤ 2 * ∑ i ∈ I, d.spray P {x,y} {u,v,z} i := by
  have hf := h.clean hp hd
  have ho := hi.mono (hf.trans (Finset.inter_subset_inter d.cut.1 (Finset.Subset.refl _)))
  have hh := d.src.sharp.strict ho
  have ha : (pos d.E I).card ≤ (pos D I).card + ∑ i ∈ I, d.spray P {x,y} {u,v,z} i := by
    apply h.accrual hp hd hi.sub
    intro i hx hy _
    have hx0 := Finset.mem_sdiff.mp (h.tips (Finset.mem_union_left _ hy))
    have hc := d.src.degree hx0.1
    have hd' := (hi.high hx).trans (deg_subset (hf.trans Finset.inter_subset_left) i)
    have hq := deg_del_inc d.E (verts d.core) i
    change deg d.E i = deg d.sand i + deg d.crowd i at hq
    rw [h.countAt hx0.2,if_pos hy] at hq
    omega
  have := hi.max_credit
  unfold credit at *;omega

lemma cap (hd : D ∈ P) :
    d.drift P u x y v z D ≤ 12 ∧ (12 ≤ d.drift P u x y v z D → pot (d.chalk u x y v z) D ≤ 2) := by
  let Q := d.chalk u x y v z
  have hg := (chosen Q D).1
  have hc : 3 * L Q D ≤ 2 * d.drops P {x,y} {u,v,z} D := by
    have hm := Finset.sum_le_sum (s:=layout Q D) (fun I hi => h.transfer hp hd (hg.fits _ hi))
    rw [←Finset.mul_sum,←Finset.mul_sum] at hm
    change 3 * L Q D ≤ 2 * ∑ i ∈ layout Q D, ∑ j ∈ id i, d.spray P {x,y} {u,v,z} j at hm
    rw [←Finset.sum_biUnion hg.disj] at hm
    exact hm.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hg.sub))
  have hh := (h.newGood ((sub_total hd).trans hp.sub) (hp.piece _ hd)).bound
  dsimp only [Q] at hc
  unfold drift
  rcases hh with hh|hh <;> unfold excess at * <;> omega

lemma native (hd : D ∈ P) (hn : D ⊆ hull P {x,y} {u,v,z}) :
    d.drift P u x y v z D ≤ 3 * seats d.E D := by
  have hs := hn.trans (h.hull_sub hp)
  have hl := d.src.sharp.thirds (lt_of_le_of_lt hs d.cut) (hp.piece _ hd) (h.oldGood hs (hp.piece _ hd))
  have ha := pos_diff (hs.trans d.cut.1) (verts D)
  have hb : (pos d.E (verts D)).card ≤ (pos D (verts D)).card + d.drops P {x,y} {u,v,z} D := by
    apply h.accrual hp hd (Finset.Subset.refl _)
    intro i hi hx he
    have hr := hp.toPacking.inherited (Finset.singleton_subset_iff.mpr hd) he
      (show ¬Disjoint ({x,y} : Finset α) (verts (total {D})) by
        rw [total_singleton];exact Finset.not_disjoint_iff.mpr ⟨i,hx,hi⟩)
    rw [total_singleton] at hr
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hn hr)).2).1 rfl
  unfold drift pot potOn
  rw [h.rate hn]
  unfold pot potOn ports at hl
  omega

end Bows
end Dock
end Liu757

module

public import OPL.Liu757.FourRows

@[expose] public section

/-!
# The nonsaturated four-link configuration and the exact occupancy rule
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



lemma Panel.no_four (h : Panel O E P) (hc : (rejected E P).card = 4)
    (hi : (ports E (total P)).card ≤ 9) (ha : ∀ e ∈ rejected E P, e.card ≤ 3)
    (ht : (ports E (total P)).card = 9 → ∀ g ∈ rejected E P, ¬Disjoint g (verts (total P))) :
    pot O (total P) ≤ 3 := by
  by_contra! hp
  have hk := h.strict (Finset.card_pos.mp (by omega))
  have hu := h.total_price
  by_cases hs : Saturated E P
  · have := h.no_slack hs (.inl ⟨hc,hi⟩) ha
    omega
  unfold Saturated at hs
  have he : 6 * pot O (total P) = 2 * ((ports E (total P)).card : ℤ) + 3 * assignments E P := by
    omega
  have hq : assignments E P = P.card * 2 :=
    Finset.sum_const_nat (fun B hb => h.tight_seats he hb)
  have hP : P.card = 1 := by omega
  obtain ⟨B,rfl⟩ := Finset.card_eq_one.mp hP
  have hb : B ∈ ({B} : Collection α) := Finset.mem_singleton_self _
  have ht' := ht (by omega)
  obtain ⟨_,_,hd⟩ := h.sharp.thirds_tight (h.inside _ hb) (h.pack.piece _ hb)
    (h.good _ hb) (h.tight he hb)
  simp only [rejected,total_singleton] at hc ha ht' hp hi
  obtain ⟨hx,hl,hm,hb'⟩ := hd.resolve_left (by intro h';have := h'.1;omega)
  have hs' : L O B = (layout O B).card * 2 :=
    Finset.sum_const_nat (fun J hj => (hb' J hj).1.2)
  have h4 : (layout O B).card = 3 := by
    rw [total_singleton] at hu
    unfold excess at hx
    omega
  have hv : ∀ g ∈ E \ B, ¬Disjoint g (verts (layout O B)) := by
    intro g hg
    obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp (ht' g hg)
    have hp : (g,x) ∈ ports E B := mem_pos.mpr ⟨hg,hx',hx⟩
    rw [←hm] at hp
    exact Finset.not_disjoint_iff.mpr ⟨x,hx,(mem_pos.mp hp).2.1⟩
  have hcan : Can (total {B}) (rejected E {B}) := by
    rw [rejected,total_singleton]
    exact ((h.good _ hb).tight hx hl).quad h4 hc ha (fun I hi => (hb' I hi).2) hv
  obtain ⟨T,hT,huT⟩ := hcan
  exact h.pack.no_restore h.inside h.sharp.piece (Finset.singleton_nonempty _)
    hT.1 (fun _ hg => huT _ (Finset.mem_filter.mp hg).1) hT.2.le

lemma full_pos (hs : ∀ g ∈ F, g.card ≤ 3)
    (hh : (pos F V).card = 3 * F.card) (he : e ∈ F) :
    (e ∩ V).card = 3 := by
  apply (Finset.sum_eq_sum_iff_of_le (s:=F) (f:=fun g => (g ∩ V).card)
    (g:=fun _ => 3) (fun g hg => (Finset.card_le_card Finset.inter_subset_left).trans
      (hs g hg))).mp _ e he
  rwa [←pos_left,Finset.sum_const,smul_eq_mul,Nat.mul_comm F.card]

end Liu757

module

public import OPL.Liu757.Sail

@[expose] public section

/-!
# Intact frames at the two identified arms
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


lemma Intact.exhausts (h : Intact O E I) : (pos E I).card = 16 := by
  have := h.2; unfold credit at this;omega

lemma Intact.two_tall (h : Intact O E I)
    (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z)
    (dx : 3 ≤ deg E x) (dy : 3 ≤ deg E y) (dz : 3 ≤ deg E z) : False := by
  let T : Finset α := {x,y,z}
  have hs : T ⊆ I := Finset.insert_subset hx (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hz))
  have hc : T.card = 3 := Finset.card_eq_three.mpr ⟨x,y,z,h1,h2,h3,rfl⟩
  have hh : ∀ u ∈ I, 2 ≤ deg E u := fun u hu =>
    (h.1.high hu).trans (deg_subset Finset.inter_subset_left u)
  have ht := Finset.sum_le_sum (s:=I \ T) (fun i hi => hh i (Finset.mem_sdiff.mp hi).1)
  rw [Finset.sum_const_nat (m:=2) (fun _ _ => rfl)] at ht
  have hd := Finset.sum_sdiff hs (f:=deg E)
  rw [← pos_right E I,h.exhausts] at hd
  have hk := Finset.card_sdiff_add_card_eq_card hs
  rw [hc,h.1.seven] at hk
  have hn : ∑ i ∈ T, deg E i = deg E x + (deg E y + deg E z) := by
    simp [T,h1,h2,h3]
  omega


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

namespace Claim
variable (h : Heads d E Q M G)
include h
lemma no_foot (ha : a.On Q M) : d.foot ∉ a.rows := by
  intro he
  obtain ⟨u,hu,h3⟩ := a.order_three he h.tail.tip ((deg_subset ha.sub _).trans
    (pendant_iff.mp ⟨_,h.tail⟩).le)
  have hn : u ≠ d.point := fun hh => Finset.disjoint_left.mp d.cross
    (show d.point ∈ d.top from Finset.mem_insert_self ..) (hh ▸ hu)
  have hv := d.internal (subset_verts (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hu)
  have hh := h3.trans ((deg_subset ha.sub u).trans (h.low hv hn));omega

lemma rim (ha : a.On Q M) (hv : v ∈ a.int) (hs : v ∈ verts d.core) : v ∈ d.top := by
  by_contra hn
  have hx : v ≠ d.point := fun hh => hn (hh.symm ▸ (show d.point ∈ d.top from Finset.mem_insert_self ..))
  have hh : a.rows.filter (v ∈ ·) ⊆ (M \ d.fixed).filter (v ∈ ·) := by
    intro e he
    obtain ⟨he,hv⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha.sub he,?_⟩,hv⟩
    intro hf
    rcases Finset.mem_insert.mp hf with rfl|hk
    · exact hn hv
    exact no_foot h ha (Finset.mem_singleton.mp hk ▸ he)
  have hh' := (a.high hv).trans ((Finset.card_le_card hh).trans (h.thin v hs hx))
  omega

lemma off (aa : Admiss Q M) (hv : d.top ∈ M) (ha : a.On Q M)
    (hi : credit M a.int = 2) (hx : d.point ∈ a.int)
    (he : e ∈ M) (hn : e ≠ d.top) (hz : d.point ∈ e) :
    e ∈ Q ∧ ∃ v ∈ e, v ∈ a.int ∧ v ∉ verts d.core := by
  have hb : ∀ e ∈ M, d.point ∈ e → e ∈ a.rows := by
    intro f hf hx'
    rw [← ha.intact hi]
    exact mem_inc.mpr ⟨hf,Finset.not_disjoint_iff.mpr ⟨_,hx',hx⟩⟩
  have he' := hb _ he hz
  refine ⟨(Finset.mem_inter.mp (ha he')).2,?_⟩
  by_contra! hnot
  have hs : e ∩ a.int ⊆ e ∩ d.top := by
    intro v hv
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_inter.mpr ⟨h1,rim h ha h2 (hnot v h1 h2)⟩
  have hc := (a.weight he').trans ((Finset.card_le_card hs).trans
    (aa.ordinary.l3.linear _ (ha he') _ (ha (hb _ hv (Finset.mem_insert_self ..))) hn))
  omega

end Claim
end Dock
end Liu757

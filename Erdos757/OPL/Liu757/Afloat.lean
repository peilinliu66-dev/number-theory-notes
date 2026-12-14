module

public import OPL.Liu757.Depot

@[expose] public section

/-!
# Actual transport and the authorized ordinary labels for the reduced systems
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


variable {C : Family α} {n : Fin 7}


lemma rampRich (hn : n = 5 ∨ n = 6) (hi : i ∈ p.U ∪ p.V) : 3 ≤ deg (p.ramp n) i := by
  have hc : i ∈ p.contacts := Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  have hx := Finset.disjoint_left.mp p.dry' hc
  have hn' := (p.outside (Finset.mem_union_right _ hc)).2
  refine hn'.trans (Finset.card_le_card ?_)
  intro g hg
  obtain ⟨he,hg⟩ := Finset.mem_filter.mp hg
  refine Finset.mem_filter.mpr ⟨mem_del.mpr ⟨he,Finset.disjoint_singleton_right.mpr ?_⟩,hg⟩
  intro hn1
  have hd : g ∈ p.d.land := Finset.mem_sdiff.mpr ⟨he,fun h => hx (subset_verts h hg)⟩
  have H {J : Finset α} (h : p.d.Leg n J) (hj : J ⊆ p.tips) : False := by
    have hm := h.arm.only hd hn1
    have hh : i ∈ insert (p.d.ρ n) J := hm ▸ hg
    exact Finset.disjoint_left.mp p.separated (hj ((Finset.mem_insert.mp hh).resolve_left (fun h => hx (h.symm ▸ p.d.loc n)))) hc
  rcases hn with rfl|rfl
  · exact H p.legs.a2 Finset.subset_union_left
  exact H p.legs.a5 Finset.subset_union_right

namespace Depot
variable {p : Fleet α} {Δ : Family α} (h : p.Depot B C f)
include h

lemma launch (hn : n = 5 ∨ n = 6) (he : e = p.left ∨ e = p.right)
    (hback : p.back n ∈ Δ) (hl : ∀ g ∈ p.d.sand, g ∉ Δ → g ∈ B)
    (hg : ∀ i, i ∉ verts p.d.core →
      deg (p.ramp n) i ≤ deg (p.across B) i + deg G i) :
    p.sailing (p.dye e C) (p.across B) G Δ n := by
  refine ⟨p.rampSharp hn,p.rampCut hn,?_,?_,?_,?_,?_,hg⟩
  · rw [p.rampDel]; exact fun _ hh => h.labels he hh
  · intro g h1 h0
    have hi := p.located hn h1 (fun hh => h0 (hh.symm ▸ hback))
    refine Finset.mem_sdiff.mpr ⟨?_,fun ht => p.topfree (Finset.mem_singleton.mp ht ▸ hi)⟩
    rcases Finset.mem_union.mp hi with h2|h2
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h2)
    have hz := p.d.sand_pure h2
    rw [hz] at h2 ⊢
    exact Finset.mem_union_right _ (hl g h2 h0)
  · intro g _ _ i hi hi'
    exact p.d.into hi (fun h => hi' (h.symm ▸ p.d.loc 4))
  · intro g _ _ hg
    rw [p.rampDel] at hg
    exact p.d.sand_pure hg
  exact fun _ ha _ _ hb _ => p.smooth.inj (p.rampLand ha) (p.rampLand hb)

lemma core (hi : i ∈ verts (p.across B)) (hv : i ∈ verts p.d.core) : i ∈ p.d.top :=
  (h.names hi).resolve_right (fun hg => (Finset.mem_sdiff.mp hg).2 hv)

lemma wax (he : e = p.left ∨ e = p.right) :
    IsL3 (p.across B ∩ insert e (p.dye e C)) := by
  apply h.lin.mono
  intro g hg
  rcases Finset.mem_insert.mp (Finset.mem_inter.mp hg).2 with rfl|hg
  · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (p.marked he))
  exact Finset.union_subset_union (Finset.erase_subset e p.block) (Finset.Subset.refl _) hg

lemma specialPair (he : e = p.left ∨ e = p.right)
    (hshort : f ∈ p.across B → f ∉ p.dye e C →
      f.card = 2 ∧ ∀ g ∈ p.across B ∩ p.dye e C, ¬ f ⊆ g)
    (hf : f ∈ p.across B) (hr : f ∉ p.dye e C)
    (hs : D ⊆ p.across B) (hfd : f ∈ D) (hp : Piece D) :
    excess (p.dye e C) D ≤ 2 := by
  have hl : measure D + 1 < measure p.d.E := by
    have := h.short
    have := Finset.card_le_card (verts_mono hs)
    have := Finset.card_le_card hs
    unfold measure at *
    omega
  have ha := (h.adm he).mono hs
  have hg := p.d.src.ih _ _ (by omega : measure D < measure p.d.E) ha hp
  apply hg.bound.resolve_right
  rintro ⟨ht,hz,hc⟩
  have h0 : p.d.ρ 0 ∉ verts D :=
    fun hi => (show p.d.ρ 0 ∉ p.d.top by simp [top]) (h.core (verts_mono hs hi) (p.d.loc _))
  exact p.d.src.no_lengthen hl ha hp hfd (hshort hf hr).1 (fun g hg =>
    (hshort hf hr).2 g (Finset.inter_subset_inter hs (Finset.Subset.refl _) hg)) h0 ht.ge hz hc

lemma parade (hn : n = 5 ∨ n = 6) (he : e = p.left ∨ e = p.right)
    (hv : p.sailing (p.dye e C) (p.across B) G Δ n)
    (hshort : f ∈ p.across B → f ∉ p.dye e C →
      f.card = 2 ∧ ∀ g ∈ p.across B ∩ p.dye e C, ¬ f ⊆ g) :
    p.Parade (p.dye e C) (p.across B) G e f := by
  refine ⟨h.short,h.adm he,fun {_} hg => (h.large hg).1,he,h.red he,p.normal h.off,h.wax he,
    fun _ h1 => h.core h1,?_,?_,fun hf hr _ => h.specialPair he hshort hf hr⟩
  · exact p.floats hn (fun _ hg => h.labels he hg) he (h.red he) (Voyage.external hv) h.side
  intro i hi
  have hc : i ∈ p.contacts := Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  exact (p.rampRich hn hi).trans (Voyage.external hv i (Finset.disjoint_left.mp p.dry' hc))

end Depot

end Fleet
end Liu757


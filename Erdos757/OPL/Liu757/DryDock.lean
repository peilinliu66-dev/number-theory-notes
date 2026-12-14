module

public import OPL.Liu757.Schooner

@[expose] public section

/-!
# Paying one mark and at most two omitted arms excludes the perfect matching
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

namespace Trio
variable (h : Trio d x y z)
include h

lemma crossing (hp : Reduces (d.line x y z) P) :
    (foreign d.E (verts d.core) P).card ≤ 1 := by
  have hs : ∀ D ∈ foreign d.E (verts d.core) P, x ∈ verts D := by
    intro D hd
    obtain ⟨hd,hh⟩ := mem_foreign.mp hd
    obtain ⟨g,hg,hn⟩ := Finset.not_subset.mp hh
    have he := (Finset.mem_insert.mp (hp.sub (sub_total hd hg))).resolve_right hn
    subst g;exact subset_verts hg (Finset.mem_insert_self ..)
  apply Finset.card_le_one.mpr
  intro D hd F hf
  by_contra hn
  exact Finset.disjoint_left.mp (hp.disj (mem_foreign.mp hd).1
    (mem_foreign.mp hf).1 hn) (hs _ hd) (hs _ hf)

lemma debit_bound (hp : Reduces (d.line x y z) P) :
    ∑ D ∈ foreign d.E (verts d.core) P, debit (d.hue x y z) (d.line x y z) ∅ d.core D ≤ 12 := by
  have hg := d.src.toChallenge.goods h.smaller h.admiss hp
  have hm := h.moving
  have ht : ∀ D ∈ foreign d.E (verts d.core) P,
      debit (d.hue x y z) (d.line x y z) ∅ d.core D ≤ 12 := by
    intro D hd
    have hv := (mem_foreign.mp hd).1
    have hs := (sub_total hv).trans hp.sub
    refine hinge_debit (x:=x) hs ?_ (hg D hv)
    intro I hi
    have hq := hi.1.mono (Finset.inter_subset_inter hs (Finset.Subset.refl _))
    have hh : Disjoint I (verts d.core) := Finset.disjoint_left.mpr fun u hu =>
      (Finset.mem_sdiff.mp (h.far (hq.sub hu))).2
    apply Or.inr
    apply hm.travel hh
    apply hq.mono
    rw [h.old]
    exact Finset.inter_subset_inter (del_subset ..) (Finset.Subset.refl _)
  have ht' := Finset.sum_le_sum ht
  rw [Finset.sum_const,nsmul_eq_mul] at ht'
  have := h.crossing hp
  omega

lemma impossible : False := by
  obtain ⟨P,hp⟩ := h.admiss.clean.reduce
  have he := h.moving.bound hp (fun _ hd => d.sea_piece (mem_native.mp hd).2
    (hp.piece _ (mem_native.mp hd).1)) h.admiss (by simp [verts])
  have hf := h.debit_bound hp
  have hh := h.high
  have hm := bill_lower (d.hue x y z) (d.line x y z \ total P)
  have hw : ({d.gang 2 5 y,d.gang 3 6 z} : Family α).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
  simp only [Finset.sdiff_empty,pos,Finset.empty_product,Finset.filter_empty,Finset.card_empty] at he
  omega

end Trio

lemma no_third (hw : d.secure) (ha : d.Coarm 1 4) (hb : d.Coarm 3 6) : False := by
  obtain ⟨_,_,_,h⟩ := three_arms hw ha (triplicate hw ha hb) hb
  exact h.impossible

end Dock
end Liu757

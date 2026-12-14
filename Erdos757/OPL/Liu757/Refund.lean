module

public import OPL.Liu757.FlarePrice

@[expose] public section

/-!
# Net exterior incidence cost, with a refund for every replacement contact
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}

lemma bound_all (hn : ∀ f ∈ F, f.card ≤ 3)
    (hi : 3*F.card ≤ (pos F U).card + k) (hd : Disjoint V U) :
    (pos F V).card ≤ k := by
  have hm := pos_bound (E:=F) (I:=V ∪ U)
    (fun g hg => (Finset.card_le_card Finset.inter_subset_left).trans (hn _ hg))
  rw [pos_add F hd] at hm
  omega

lemma price_all (hf : ∀ W, Disjoint W U → (pos F W).card ≤ j + k)
    (hi : Disjoint I U) (hn : j ≤ (pos N I).card)
    (hd : ∀ x, x ∉ U → deg N x ≤ deg F x)
    (hv : Disjoint V U) : (pos F V).card ≤ (pos N V).card + k := by
  have hs : Disjoint (I \ V) V := Finset.sdiff_disjoint
  have ha := hf ((I \ V) ∪ V) (Finset.disjoint_union_left.mpr ⟨hi.mono_left Finset.sdiff_subset,hv⟩)
  have hb := hn.trans (Finset.card_le_card (pos_mono (Finset.Subset.refl _)
    (show I ⊆ (I \ V) ∪ V by
      intro x hx
      by_cases hx' : x ∈ V
      · exact Finset.mem_union_right _ hx'
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hx'⟩))))
  rw [pos_add _ hs] at ha hb
  have hc := pos_change (V:=I \ V) (fun x hx => hd x (Finset.disjoint_left.mp hi
    (Finset.mem_sdiff.mp hx).1))
  omega

lemma adjoint_price (hg : Disjoint (del E U) N)
    (hc : ∀ V, Disjoint V U → (pos (Inc E U) V).card ≤ (pos N V).card + k)
    (V : Finset α) (hv : Disjoint V U) :
    (pos E V).card ≤ (pos (del E U ∪ N) V).card + k := by
  have hh := pos_add_edges V (inc_disj E U).symm
  rw [combine] at hh
  rw [hh,pos_add_edges _ hg]
  have := hc V hv
  omega

lemma priced_pair (hne : e ≠ f) (h₁ : (e \ U).card = j) (h₂ : (f \ U).card = k) :
    j + k ≤ (pos {e,f} (verts {e,f} \ U)).card := by
  have h : ∀ g ∈ ({e,f} : Family α), g ∩ (verts {e,f} \ U) = g \ U := by
    intro g hg
    ext x
    simp only [Finset.mem_inter,Finset.mem_sdiff]
    have : x ∈ g → x ∈ verts {e,f} := fun hx => subset_verts hg hx
    tauto
  rw [pos_left,Finset.sum_insert (by simpa using hne),Finset.sum_singleton,h e (by simp),
    h f (by simp),h₁,h₂]

end Liu757

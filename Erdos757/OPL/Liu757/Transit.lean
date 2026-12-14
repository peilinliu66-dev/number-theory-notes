module

public import OPL.Liu757.WharfBill

@[expose] public section

/-!
# Paying for a change of opposite names independently of the exterior
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

abbrev made (d : Dock α) (K : Family α) := d.fixed ∪ K
abbrev point (d : Dock α) := d.ρ 1
abbrev t (d : Dock α) := d.ρ 4
abbrev hub (d : Dock α) := d.ρ 0
lemma old (d : Dock α) (i : Fin 7) : d.ρ i ∈ verts d.E := verts_mono d.inside (d.loc i)
lemma no_t (d : Dock α) : d.t ∉ verts d.fixed := by
  intro hh
  obtain ⟨e,he,hx⟩ := mem_verts.mp hh
  simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl <;> simp [top,foot,t] at hx

lemma fix2 (d : Dock α) : d.fixed.card = 2 := Finset.card_pair d.apart

lemma top_here (d : Dock α) (K : Family α) : d.top ∈ d.made K :=
  Finset.mem_union_left _ (Finset.mem_insert_self ..)
lemma foot_here (d : Dock α) (K : Family α) : d.foot ∈ d.made K :=
  Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

lemma rim_to_new (d : Dock α) (hv : v ∈ verts d.core) (ht : v ≠ d.t) : v ∈ d.top ∪ d.foot := by
  rw [d.names] at hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  fin_cases i <;> simp [top,foot,t] at *

lemma exclusive (d : Dock α) (hg : e ∈ d.fixed) (hx : d.hub ∈ e) : e = d.foot := by
  rcases Finset.mem_insert.mp hg with rfl|hh
  · simp [top,hub] at hx
  exact Finset.mem_singleton.mp hh

structure Transit (d : Dock α) (K Q : Family α) : Prop where
  tail : d.hub ∉ verts K
  lost : d.t ∉ verts K
  sub : verts K ⊆ verts d.E
  apart : Disjoint d.fixed K
  thin : ∀ v ∈ verts d.core, v ≠ d.point → deg K v ≤ 1
  give : ∀ e ∈ d.land, ∃ f ∈ K, f ⊆ e.image d.collapse
  width : K.card ≤ d.land.card
  expense : bill Q K ≤ bill d.O d.land
  labels : d.fixed ⊆ Q
  big : ∀ {e}, e ∈ K → 2 ≤ e.card

namespace Transit
variable (h : Transit d K Q)
include h

lemma absent : d.t ∉ verts (d.made K) := by
  intro hh
  obtain ⟨e,he,hx⟩ := mem_verts.mp hh
  rcases Finset.mem_union.mp he with he|he
  · exact d.no_t (subset_verts he hx)
  exact h.lost (subset_verts he hx)

lemma shrunk : (verts (d.made K)).card < (verts d.E).card := by
  apply Finset.card_lt_card
  refine ⟨?_,fun ha => h.absent (ha (d.old 4))⟩
  intro i hi
  obtain ⟨e,he,hx⟩ := mem_verts.mp hi
  rcases Finset.mem_union.mp he with he|he
  · exact verts_mono d.inside (d.internal (subset_verts he hx))
  exact h.sub (subset_verts he hx)

lemma left : d.made K \ d.fixed = K := by
  ext e
  simp only [made,Finset.mem_union,Finset.mem_sdiff]
  constructor
  · exact fun hh => hh.1.resolve_left hh.2
  exact fun he => ⟨.inr he,Finset.disjoint_right.mp h.apart he⟩

lemma high (ha : Admiss Q (d.made K)) : 2 ≤ pot Q (d.made K) := by
  have ho := d.ticket ha.clean Finset.subset_union_left (fun e he => by
    obtain ⟨f,hf,hf'⟩ := h.give e he
    exact ⟨f,Finset.mem_union_right _ hf,hf'⟩)
  have hc : bill Q d.fixed = 4 := by
    rw [ha.bill_ordinary (Finset.subset_inter Finset.subset_union_left h.labels),d.fix2]
  have hi := bill_add Q h.apart
  rw [hc] at hi
  have he := bill_diff d.O d.inside
  have hb := bill_lower d.O d.core
  rw [d.five] at hb
  have hh := h.expense
  have hs := h.shrunk
  have hx := d.src.high
  unfold land at hh
  unfold made at hs ho ⊢
  unfold pot potOn at hx ⊢
  omega

lemma small : measure (d.made K) + 1 < measure d.E := by
  have hc := Finset.card_sdiff_add_card_eq_card d.inside
  rw [d.five] at hc
  have hk := h.width
  have hh : (d.made K).card = 2 + K.card := by
    rw [made,Finset.card_union_of_disjoint h.apart,d.fix2]
  have hs := h.shrunk
  unfold land at hk; unfold measure;omega

lemma big' (he : e ∈ d.made K) : 2 ≤ e.card := by
  rcases Finset.mem_union.mp he with he|he
  · rcases Finset.mem_insert.mp he with rfl|hh
    · rw [d.head3];decide
    rw [Finset.mem_singleton.mp hh,d.tail3];decide
  exact h.big he

lemma pendant : Pendant (d.made K) d.foot d.hub := by
  refine ⟨d.foot_here _,Finset.mem_insert_self ..,?_⟩
  intro f hf hx
  exact d.exclusive ((Finset.mem_union.mp hf).resolve_right (fun hh => h.tail (subset_verts hh hx))) hx


lemma refit (ha : Admiss Q (d.made K))
    (hm : Voyage d.O E Q (d.made K) d.core G d.fixed σ Δ)
    (he : E ⊆ d.E) (hc : c ≤ 1) (hn : Δ.card ≤ c) (hg : ∀ U, (pos G U).card ≤ c)
    (hl : ∀ e ∈ K, e ∈ Q → e ∈ E ∩ d.O ∨
      (d.point ∈ e ∧ e.image (Equiv.swap d.point d.t) ∈ E ∩ d.O))
    (hv : ∀ e ∈ K, e ∉ del E (verts d.core) → ¬Disjoint e (verts d.core))
    (hs : c = 1 → ∃ U ∈ d.made K, U.card = 2 ∧ d.point ∈ U ∧
      (∀ f ∈ d.made K, d.point ∈ f → f = d.top ∨ f = U) ∧
      (∀ f ∈ d.made K ∩ Q, ¬ U ⊆ f)) : Refit d E Q (d.made K) G σ Δ c := by
  refine ⟨⟨hm.fromOld,?_,h.absent,?_,h.pendant,hm.external⟩,hm,he,ha,
    fun hi => h.big' hi,h.high ha,h.small,hc,hn,hg,d.top_here _,?_,hs⟩
  · rw [h.left];exact h.thin
  · rw [h.left];exact hl
  intro e hx hy
  rcases Finset.mem_union.mp hx with ht|hk
  · rcases Finset.mem_insert.mp ht with rfl|ht
    · exact Finset.not_disjoint_iff.mpr ⟨d.point,Finset.mem_insert_self ..,
        Finset.mem_union_left _ (Finset.mem_insert_self ..)⟩
    rw [Finset.mem_singleton.mp ht]
    exact Finset.not_disjoint_iff.mpr ⟨d.hub,Finset.mem_insert_self ..,
      Finset.mem_union_right _ (Finset.mem_insert_self ..)⟩
  obtain ⟨i,hi,hc⟩ := Finset.not_disjoint_iff.mp (hv _ hk hy)
  exact Finset.not_disjoint_iff.mpr ⟨i,hi,d.rim_to_new hc
    (fun hi' => h.lost (subset_verts hk (hi' ▸ hi)))⟩

end Transit
end Dock
end Liu757

module

public import OPL.Liu757.Unmark

@[expose] public section

/-!
# A surviving connected subfamily pins two of the three links
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}



structure Planted (E : Family α) (v : α) (D : Family α) : Prop where
  sub : D ⊆ E
  two : 2 ≤ deg D v
  united : Joined (del D {v})
  covers : verts D \ {v} ⊆ verts (del D {v})

lemma Packing.carries (h : Packing P) (hs : H ⊆ total P) (hn : H.Nonempty)
    (hj : Joined H) : ∃ B ∈ P, H ⊆ B := by
  obtain ⟨e,he⟩ := hn
  obtain ⟨B,hb,heb⟩ := mem_total.mp (hs he)
  refine ⟨B,hb,?_⟩
  intro f hf
  by_contra hn
  have hi : H ∩ B ⊆ H := Finset.inter_subset_left
  have hn' : (H \ (H ∩ B)).Nonempty :=
    ⟨f,Finset.mem_sdiff.mpr ⟨hf,fun hh => hn (Finset.mem_inter.mp hh).2⟩⟩
  obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp
    (hj _ hi ⟨e,Finset.mem_inter.mpr ⟨he,heb⟩⟩ hn')
  obtain ⟨g,hg,hxg⟩ := mem_verts.mp hy
  obtain ⟨hg,hng⟩ := Finset.mem_sdiff.mp hg
  have hv := verts_mono (show H ∩ B ⊆ B from Finset.inter_subset_right) hx
  have hme : ¬Disjoint g (verts B) := Finset.not_disjoint_iff.mpr ⟨x,hxg,hv⟩
  have hm := h.inherited (Finset.singleton_subset_iff.mpr hb) (hs hg) (by simpa using hme)
  rw [total_singleton] at hm
  exact hng (Finset.mem_inter.mpr ⟨hg,hm⟩)

namespace Planted
variable (h : Planted E v D)
include h

lemma row : ∃ e ∈ D, v ∈ e := by
  have hh : 0 < (fan D v).card := by rw [fan,inc_singleton];exact lt_of_lt_of_le (by decide) h.two
  obtain ⟨e,he⟩ := Finset.card_pos.mp hh
  exact ⟨e,mem_fan.mp he⟩

lemma here : v ∈ verts E := by
  obtain ⟨e,he,hv⟩ := h.row
  exact subset_verts (h.sub he) hv

lemma live (hl : ∀ {e}, e ∈ E → 2 ≤ e.card) : (del D {v}).Nonempty := by
  obtain ⟨e,he,hv⟩ := h.row
  have hh := hl (h.sub he)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (e.erase v).card from by
    have := Finset.card_erase_add_one hv;omega)
  obtain ⟨hy,hx⟩ := Finset.mem_erase.mp hx
  obtain ⟨g,hg,_⟩ := mem_verts.mp (h.covers (Finset.mem_sdiff.mpr
    ⟨subset_verts he hx,by simpa using hy⟩))
  exact ⟨g,hg⟩

lemma pin (hp : Piece E) (hl : ∀ {e}, e ∈ E → 2 ≤ e.card)
    (hr : Packing P) (ht : total P = del E {v}) (hv : deg E v = 3) :
    Piece (del E {v}) := by
  have hs : del D {v} ⊆ total P := by
    rw [ht]
    intro e he
    exact mem_del.mpr ⟨h.sub (mem_del.mp he).1,(mem_del.mp he).2⟩
  obtain ⟨B,hb,hdb⟩ := hr.carries hs (h.live hl) h.united
  have hu : del E {v} ⊂ E := pin_delete (Finset.singleton_subset_iff.mpr h.here)
    (Finset.singleton_nonempty _)
  have heq : P = {B} := by
    refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hb)
    intro C hc
    by_contra hn
    have hne : C ≠ B := fun h' => hn (Finset.mem_singleton.mpr h')
    have hd := hr.disj hc hb hne
    have hsub : ({C} : Collection α) ⊆ P := Finset.singleton_subset_iff.mpr hc
    have hi : Inside E {C} := by
      simp only [Inside,Finset.mem_singleton,forall_eq]
      apply Finset.ssubset_of_subset_of_ssubset _ hu
      rw [←ht]
      exact sub_total hc
    have hh := (hr.piece _ hc).singleton.strict (c:=fun _ => 1) hi hp
      (Finset.singleton_nonempty _) (by simpa using (hr.piece _ hc).one E)
    rw [Finset.sum_singleton] at hh
    have hk : links E {C} ⊆ fan E v \ fan D v := by
      intro e he
      have hr' := mem_links.mp (hr.links_mono hsub he)
      rw [ht] at hr'
      have hh' : e ∈ E \ del E {v} := Finset.mem_sdiff.mpr ⟨hr'.1,hr'.2.1⟩
      rw [inc_del] at hh'
      apply Finset.mem_sdiff.mpr
      refine ⟨hh',fun hl' => ?_⟩
      have hg := (mem_links.mp he).2.2
      rw [total_singleton] at hg
      obtain ⟨x,hxe,hx⟩ := Finset.not_disjoint_iff.mp hg
      have hnv : x ≠ v := by
        rintro rfl
        apply not_del E x
        rw [←ht]
        exact verts_mono (sub_total hc) hx
      exact Finset.disjoint_left.mp hd hx (verts_mono hdb
        (h.covers (Finset.mem_sdiff.mpr ⟨subset_verts (mem_fan.mp hl').1 hxe,by simpa using hnv⟩)))
    have hss : fan D v ⊆ fan E v := fun _ hg =>
      mem_fan.mpr ⟨h.sub (mem_fan.mp hg).1,(mem_fan.mp hg).2⟩
    have ha := Finset.card_le_card hk
    have hh' := Finset.card_sdiff_add_card_eq_card hss
    rw [fan,fan,inc_singleton,inc_singleton] at hh'
    unfold fan at ha
    have := h.two
    omega
  rw [heq,total_singleton] at ht
  exact ht ▸ hr.piece _ hb

end Planted
end Liu757

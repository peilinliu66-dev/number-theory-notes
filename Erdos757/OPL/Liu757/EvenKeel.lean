module

public import OPL.Liu757.Anchor

@[expose] public section

/-!
# The ordinary comparison: incidence and cost identities
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

namespace Smooth
variable (h : Smooth d)
include h

lemma apart : Disjoint d.fixed d.kit := by
  apply Finset.disjoint_right.mpr
  intro f hf hh
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
  rcases Finset.mem_insert.mp hh with hh|hh
  · exact h.new _ he hh
  have hx : d.hub ∈ d.close e := by rw [Finset.mem_singleton.mp hh];exact Finset.mem_insert_self ..
  exact d.no_hub he (d.fetch hx (d.nodup (by decide)))

lemma labels (he : e ∈ d.land) : d.close e ∈ d.seam ↔ e ∈ d.O := by
  constructor
  · intro hh
    have hr := (Finset.mem_union.mp hh).resolve_left (Finset.disjoint_right.mp h.apart
      (Finset.mem_image_of_mem _ he))
    obtain ⟨u,hu,heq⟩ := Finset.mem_image.mp hr
    obtain ⟨hu₁,hu₂⟩ := Finset.mem_inter.mp hu
    exact h.inj hu₁ he heq ▸ hu₂
  exact fun hh => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨he,hh⟩))

lemma size (he : e ∈ d.land) : (d.close e).card = e.card := by
  by_cases hh : d.t ∈ e
  · have hn : d.point ∉ e := fun h' => h.off _ he h' hh
    rw [close,collapse,fuse_add hh,Finset.card_insert_of_notMem
      (fun hx => hn (Finset.mem_erase.mp hx).2),Finset.card_erase_add_one hh]
  rw [close,collapse,fuse_same hh]

omit h in
lemma degree (hx : x ≠ d.point) : deg d.kit x ≤ deg d.land x := by
  have hs : d.kit.filter (x ∈ ·) ⊆ (d.land.filter (x ∈ ·)).image d.close := by
    intro e he
    obtain ⟨he,hx'⟩ := Finset.mem_filter.mp he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hf,d.fetch hx' hx⟩)
  exact (Finset.card_le_card hs).trans Finset.card_image_le

lemma preserve (hx : x ≠ d.t) : deg d.land x ≤ deg d.kit x := by
  have hs : (d.land.filter (x ∈ ·)).image d.close ⊆ d.kit.filter (x ∈ ·) := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hf,hx'⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hf,d.into hx' hx⟩
  have ht := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn (h.inj.mono (by intro i hi;exact (Finset.mem_filter.mp hi).1))] at ht
  exact ht

lemma budget : bill d.seam d.kit = bill d.O d.land := by
  rw [bill,kit,Finset.sum_image h.inj,bill]
  exact Finset.sum_congr rfl fun _ he => by simp only [fee,h.size he,h.labels he]

lemma transit : Transit d d.kit d.seam := by
  refine ⟨?_,?_,?_,h.apart,fun v hv hx => (degree (d:=d) hx).trans (d.solo hv),
    fun e he => ⟨_,Finset.mem_image_of_mem _ he,Finset.Subset.refl _⟩,
    Finset.card_image_le,h.budget.le,Finset.subset_union_left,?_⟩
  · intro hh
    obtain ⟨f,hf,hv⟩ := mem_verts.mp hh
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
    exact d.no_hub he (d.fetch hv (d.nodup (by decide)))
  · intro hh
    obtain ⟨f,hf,hv⟩ := mem_verts.mp hh
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
    exact d.nameless e hv
  · intro v hv
    obtain ⟨f,hf,hv⟩ := mem_verts.mp hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
    by_cases hx : v = d.point
    · subst v;exact d.old 1
    exact subset_verts (Finset.mem_sdiff.mp he).1 (d.fetch hv hx)
  intro f hf
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
  rw [h.size he];exact d.src.large (Finset.mem_sdiff.mp he).1

end Smooth
end Dock
end Liu757

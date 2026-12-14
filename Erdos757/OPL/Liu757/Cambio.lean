module

public import OPL.Liu757.TwoShores

@[expose] public section

/-!
# Renaming and separating the exterior rows
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


lemma InQ.relabel (h : InQ E) (π : α ≃ α) (hl : IsL3 (printRows π E)) :
    InQ (printRows π E) := by
  apply InQ.build hl
  intro D hs hn
  obtain ⟨F,hf,rfl⟩ := print_pre hs
  have hh : F.Nonempty := by
    obtain ⟨e,he⟩ := hn
    obtain ⟨g,hg,_⟩ := Finset.mem_image.mp he
    exact ⟨g,hg⟩
  obtain ⟨hc,ha⟩ := h.secure hf hh
  rw [Secure,print_card π.injective,print_size π.injective]
  refine ⟨hc,fun he => ha ?_⟩
  have hs : printRows π.symm (printRows π F) = F := by
    rw [print_comp,show (π.symm : α → α) ∘ π = id by funext z;exact π.symm_apply_apply z]
    have ht : (Finset.image (id : α → α)) = id := by funext s;simp
    rw [printRows,ht];simp
  rcases he with ⟨φ,hφ,he⟩|⟨φ,hφ,he⟩
  · exact .inl ⟨_,π.symm.injective.comp hφ,by rw [← print_comp,← he,hs]⟩
  exact .inr ⟨_,π.symm.injective.comp hφ,by rw [← print_comp,← he,hs]⟩

namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

def Single (d : Dock α) : Prop := ∀ g ∈ d.land, (g ∩ verts d.core).card ≤ 1

lemma Single.uniq (h : d.Single) (hg : g ∈ d.land) (hi : x ∈ g) (hx : x ∈ verts d.core)
    (hj : y ∈ g) (hy : y ∈ verts d.core) : x = y :=
  Finset.card_le_one.mp (h _ hg) _ (Finset.mem_inter.mpr ⟨hi,hx⟩)
    _ (Finset.mem_inter.mpr ⟨hj,hy⟩)

lemma Single.other (h : d.Single) {i j : Fin 7} (hn : i ≠ j)
    (hg : g ∈ d.land) (hi : d.ρ i ∈ g) : d.ρ j ∉ g :=
  fun hj => d.nodup hn (h.uniq hg hi (d.loc i) hj (d.loc j))

lemma Single.arms (h : d.Single) (he : Pendant d.land e d.point) (hf : Pendant d.land f d.t) :
    Arms d e f :=
  ⟨he,hf,fun h' => h.other (show (1:Fin 7) ≠ 4 by decide) he.edge he.tip (h'.symm ▸ hf.tip)⟩

lemma Single.loose (h : d.Single) : d.Unlinked := fun _ hg hx =>
  h.other (by decide) (Finset.mem_inter.mp hg).1 hx

lemma old_labels (d : Dock α) : InQ (d.land ∩ d.O) := by
  apply d.src.admiss.ordinary.mono
  intro g hg
  obtain ⟨hg,ho⟩ := Finset.mem_inter.mp hg
  obtain ⟨hk,hn⟩ := Finset.mem_sdiff.mp hg
  exact Finset.mem_inter.mpr ⟨hk,d.src.tagged ho (fun he => hn (he.symm ▸ d.figure.mark d.src))⟩

lemma Smooth.valid (h : Smooth d) (hh : InQ d.seam) : Admiss d.seam d.deck := by
  refine ⟨fun g hg => Finset.card_pos.mp (by have := h.transit.big' hg;omega),?_,
    hh.mono Finset.inter_subset_right⟩
  intro g hg
  rcases Finset.mem_union.mp hg with hg|hg
  · rcases Finset.mem_insert.mp hg with rfl|hg
    · exact d.head3.le
    exact (Finset.mem_singleton.mp hg).symm ▸ d.tail3.le
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hg
  rw [h.size hk]
  exact d.src.admiss.size _ (Finset.mem_sdiff.mp hk).1

lemma Single.hits (h : d.Single) (hg : g ∈ d.land) :
    (d.close g ∩ verts d.core).card ≤ 1 := by
  have ht : d.close g ∩ verts d.core ⊆ (g ∩ verts d.core).image d.collapse := by
    intro x hx
    obtain ⟨hx,hc⟩ := Finset.mem_inter.mp hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨_,Finset.mem_inter.mpr ⟨hz,?_⟩,rfl⟩
    by_cases hz' : z = d.t
    · subst z;exact d.loc 4
    rwa [collapse,fuse_other hz'] at hc
  exact (Finset.card_le_card ht).trans (Finset.card_image_le.trans (h _ hg))
end Dock
end Liu757

module

public import OPL.Liu757.Timber

@[expose] public section

/-!
# Peeling the two new ordinary rows after a pair is charged
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

lemma InQ_attach (ha : InQ E) (hc : e.card = 3) (hx : x ∈ e) (hn : x ∉ verts E)
    (hl : ∀ g ∈ E, (e ∩ g).card ≤ 1) : InQ (insert e E) := by
  have hh := (ha.admiss.add_tip hc (fun g hg => hl _ (Finset.mem_inter.mp hg).1) hx hn).ordinary
  rwa [Finset.inter_self] at hh

lemma narrow (d : Dock α) (hg : g ∈ d.land) (ho : g ∈ d.O) :
    (d.foot ∩ g).card ≤ 1 := by
  have hf : d.foot ∈ d.core := by
    have he : ({0,5,6} : Finset (Fin 7)) ∈ f7 := by unfold f7;decide
    simpa [foot] using (Finset.mem_image_of_mem (Finset.image d.ρ) he)
  exact d.src.lin.linear _ (d.sub hf) _ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hg).1,ho⟩)
    (fun hh => (Finset.mem_sdiff.mp hg).2 (hh ▸ hf))

variable {w : α}
namespace Over
variable (h : Over d e f w)
include h

lemma top_narrow (hg : g ∈ d.keep e f ∩ d.O) : (d.top ∩ g).card ≤ 1 := by
  obtain ⟨hg,hg'⟩ := Finset.mem_inter.mp hg
  have hp := (h.miss hg).1
  have hn := h.loose _ (Finset.mem_inter.mpr ⟨h.wk hg,hg'⟩)
  change d.ρ 1 ∉ g at hp
  apply Finset.card_le_one.mpr
  intro i hi j hj
  simp only [Finset.mem_inter,top,Finset.mem_insert,Finset.mem_singleton] at hi hj
  grind

lemma ordinary : InQ (d.tag e f) := by
  have hi := h.calm.clear.ordinary.mono (Finset.inter_subset_inter h.keep_sub (Finset.Subset.refl _))
  have hn : d.point ∉ verts (d.keep e f ∩ d.O) := by
    intro hv
    obtain ⟨g,hg,hx⟩ := mem_verts.mp hv
    exact (h.miss (Finset.mem_inter.mp hg).1).1 hx
  have hu := InQ_attach hi d.head3 (show d.point ∈ d.top from Finset.mem_insert_self ..)
    hn (fun _ => h.top_narrow)
  have hh : d.tag e f = insert d.foot (insert d.top (d.keep e f ∩ d.O)) := by
    ext;simp [tag,fixed];tauto
  rw [hh]
  apply InQ_attach hu d.tail3 (show d.hub ∈ d.foot from Finset.mem_insert_self ..)
  · intro hh
    obtain ⟨g,hg,hx⟩ := mem_verts.mp hh
    rcases Finset.mem_insert.mp hg with rfl|hg
    · simp [hub,top] at hx
    exact d.no_hub (h.wk (Finset.mem_inter.mp hg).1) hx
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl|hg
  · rw [Finset.disjoint_iff_inter_eq_empty.mp d.cross.symm];simp
  have h' := Finset.mem_inter.mp hg
  exact d.narrow (h.wk h'.1) h'.2

lemma admiss : Admiss (d.tag e f) (d.shortdeck e f w) := by
  refine ⟨fun g hg => Finset.card_pos.mp (by have := h.transit.big' hg;omega),?_,
    h.ordinary.mono Finset.inter_subset_right⟩
  intro g hg
  rcases Finset.mem_union.mp hg with hg|hg
  · rcases Finset.mem_insert.mp hg with rfl|hg
    · exact d.head3.le
    exact (Finset.mem_singleton.mp hg).symm ▸ d.tail3.le
  rcases Finset.mem_insert.mp hg with rfl|hg
  · rw [h.tie_size];decide
  exact h.calm.clear.size _ (h.keep_sub hg)

end Over
end Dock
end Liu757

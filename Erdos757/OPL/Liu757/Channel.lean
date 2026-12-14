module

public import OPL.Liu757.Shore

@[expose] public section

/-!
# Joining exterior components costs three original arms (§11)
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

lemma hoop_charge (d : Dock α) (D : Family α) :
    (Inc d.land (d.hoops D)).card ≤ (d.hoops D).card := by
  refine (inc_le_pos ..).trans ?_
  rw [pos_right]
  have hh := Finset.sum_le_sum (s:=d.hoops D) (fun i hi => d.solo (hoop_iff.mp hi).1)
  simpa using hh

lemma sea_far (d : Dock α) (hs : B ⊆ d.sand) : Disjoint (verts B) (verts d.core) := by
  refine Finset.disjoint_left.mpr ?_
  intro i hi
  obtain ⟨e,he,hx⟩ := mem_verts.mp hi
  exact d.leave (hs he) hx

namespace Berthed
variable (h : Berthed d P)
include h

lemma follow (hd : D ∈ P) (he : e ∈ d.E) (hx : x ∈ e)
    (hv : x ∈ verts D) (hs : x ∉ verts d.core) (hn : e ∉ d.sand) :
    e ∈ Inc d.land (d.hoops D) := by
  have hl : e ∈ d.land := Finset.mem_sdiff.mpr ⟨he,fun hh => hs (subset_verts hh hx)⟩
  obtain ⟨u,hu,hc⟩ := Finset.not_disjoint_iff.mp
    (show ¬Disjoint e (verts d.core) from fun hh => hn (mem_del.mpr ⟨he,hh⟩))
  have hp := h.contained hd hl (d.into hx (fun h => hs (by subst x;exact d.loc 4))) hv
  exact mem_inc.mpr ⟨hl,Finset.not_disjoint_iff.mpr ⟨u,hu,hoop_iff.mpr ⟨hc,
      fun heq => d.no_hub hl (by subst u;exact hu),hp (Finset.mem_image_of_mem _ hu)⟩⟩⟩

lemma lone (hw : d.secure) (hd : D ∈ P) (hx : x ∈ verts D) (hn : x ∉ verts d.core)
    (he : x ∉ verts d.sand) : 3 ≤ (d.hoops D).card := by
  have hv : x ∈ verts d.E := by
    obtain ⟨e,hh,hi⟩ := mem_verts.mp hx
    rcases Finset.mem_union.mp (h.red.sub (sub_total hd hh)) with hg|hg
    · exact (hn (d.internal (subset_verts hg hi))).elim
    obtain ⟨f,hf,heq⟩ := Finset.mem_image.mp hg
    subst e
    exact subset_verts (Finset.mem_sdiff.mp hf).1 (d.fetch hi (fun hh => hn (by subst x;exact d.loc 1)))
  have hs : fan d.E x ⊆ Inc d.land (d.hoops D) := by
    intro e hh
    obtain ⟨hg,hx'⟩ := mem_fan.mp hh
    exact h.follow hd hg hx' hx hn (fun hh => he (subset_verts hh hx'))
  obtain ⟨e,hg,hi⟩ := mem_verts.mp hv
  obtain ⟨hl,hnew⟩ := mem_inc.mp (hs (mem_fan.mpr ⟨hg,hi⟩))
  obtain ⟨v,hv,hm⟩ := Finset.not_disjoint_iff.mp hnew
  exact ((high_shore hw hl hv (hoop_iff.mp hm).1).2 x hi hn).trans
    ((inc_singleton d.E x).ge.trans ((Finset.card_le_card hs).trans (d.hoop_charge D)))

lemma sand_sub (hd : D ∈ P) :
    verts (Inc d.sand (verts D)) ⊆ verts D := by
  intro x hx
  obtain ⟨e,he,hi⟩ := mem_verts.mp hx
  obtain ⟨hs,ht⟩ := mem_inc.mp he
  obtain ⟨v,hv,hj⟩ := Finset.not_disjoint_iff.mp ht
  have heq := d.sand_eq hs
  have hh := h.contained hd (d.sand_in hs) (show v ∈ d.close e by rw [heq];exact hv) hj
  rw [heq] at hh; exact hh hi

lemma through (hd : D ∈ P)
    (he : e ∈ Inc (d.E \ Inc d.sand (verts D)) (verts (Inc d.sand (verts D)))) :
    e ∈ Inc d.land (d.hoops D) := by
  obtain ⟨he,hh⟩ := mem_inc.mp he
  obtain ⟨he,ho⟩ := Finset.mem_sdiff.mp he
  obtain ⟨x,hx,hv⟩ := Finset.not_disjoint_iff.mp hh
  have hs : Inc d.sand (verts D) ⊆ d.sand := Finset.filter_subset ..
  have hz := h.sand_sub hd hv
  exact h.follow hd he hx hz (Finset.disjoint_left.mp (d.sea_far hs) hv)
    (fun hy => ho (mem_inc.mpr ⟨hy,Finset.not_disjoint_iff.mpr ⟨_,hx,hz⟩⟩))

end Berthed
end Dock
end Liu757

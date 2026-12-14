module

public import OPL.Liu757.RefitKept

@[expose] public section

/-!
# The actual triple component reaches every old arm and all boundary vertices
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


namespace Refit
variable {p : Fleet α} (h : p.Refit f)
local notation "B₁" => insert f p.d.sand
local notation "C₁" => insert f p.d.board
local notation "M₁" => p.across B₁
include h


lemma hand (hr : Reduces M₁ P) (hd : D ∈ P) (hrun : Runway p.d.board U V F)
    (hi : i ∈ U) (hh : i ∈ verts D) :
    ∃ j ∈ V, j ∈ verts D := by
  obtain ⟨a,ha,_,hia,b,hb,_,hab,hbv⟩ := hrun.route i hi ∅ (by simp)
  have hda := h.shore hr hd (h.liveBoard hr (hrun.forward.sub ha)) hia hh
  obtain ⟨j,hj,hj'⟩ := Finset.not_disjoint_iff.mp hab
  have hdb := h.shore hr hd (h.liveBoard hr (hrun.forward.sub hb)) hj' (subset_verts hda hj)
  obtain ⟨k,hk,hk'⟩ := Finset.not_disjoint_iff.mp hbv
  exact ⟨k,hk',subset_verts hdb hk⟩

lemma fourArms (hr : Reduces M₁ P) (hd : D ∈ P) (hf : f ∈ D) : p.jaws ⊆ D := by
  have H {F : Family α} {L Q : Finset α} {e : Finset α} (hw : Runway p.d.board L Q F)
      (hl : ∃ i ∈ f, i ∈ L) (he : e ∈ p.jaws) (hq : Q ⊆ e) : e ∈ D := by
    obtain ⟨i,hi,hj⟩ := hl
    obtain ⟨j,hq',hh⟩ := h.hand hr hd hw hj (subset_verts hf hi)
    exact h.shore hr hd (h.liveArm hr he) (hq hq') hh
  obtain ⟨B,hb⟩ := p.ring.w1.rev.runway (by rw [Finset.union_comm];exact p.pick.j1)
  obtain ⟨C,hc⟩ := p.ring.w2.runway p.pick.j2
  obtain ⟨E,he⟩ := p.ring.w4.rev.runway (by rw [Finset.union_comm];exact p.pick.j4)
  obtain ⟨G,hg⟩ := p.ring.w5.runway p.pick.j5
  intro e he'
  have hh : e = p.left ∨ e = p.right ∨ e = p.port ∨ e = p.star := by simpa [jaws] using he'
  rcases hh with rfl|rfl|rfl|rfl
  · exact H hg h.zOverlap he' (Finset.subset_insert ..)
  · exact H hb h.wOverlap he' (Finset.subset_insert ..)
  · exact H hc h.wOverlap he' (Finset.subset_insert ..)
  exact H he h.zOverlap he' (Finset.subset_insert ..)

lemma names (hr : Reduces M₁ P) (hd : D ∈ P) (hf : f ∈ D) :
    p.tips ∪ p.contacts ⊆ verts D := by
  have h1 := h.fourArms hr hd hf
  have hu : p.U ⊆ verts D := (Finset.subset_insert ..).trans (subset_verts (h1 (p.marked (.inl rfl))))
  have hv : p.V ⊆ verts D := (Finset.subset_insert ..).trans (subset_verts (h1 (p.marked (.inr rfl))))
  have ht : p.T ⊆ verts D := (Finset.subset_insert ..).trans (subset_verts (h1 (show p.port ∈ p.jaws by simp [jaws])))
  have hi : p.I ⊆ verts D := (Finset.subset_insert ..).trans (subset_verts (h1 (show p.star ∈ p.jaws by simp [jaws])))
  refine Finset.union_subset ?_ (Finset.union_subset (Finset.union_subset (Finset.union_subset hu hv) ht) hi)
  obtain ⟨C,hc⟩ := p.ring.w2.runway p.pick.j2
  obtain ⟨G,hg⟩ := p.ring.w5.runway p.pick.j5
  intro i hx
  rcases Finset.mem_union.mp hx with hw|hz
  · obtain ⟨a,ha,_,hia,b,hb,_,hab,hbv⟩ := hc.route i hw ∅ (by simp)
    obtain ⟨j,hj,hj'⟩ := Finset.not_disjoint_iff.mp hbv
    have hdb := h.shore hr hd (h.liveBoard hr (hc.forward.sub hb)) hj (ht hj')
    obtain ⟨k,hk,hk'⟩ := Finset.not_disjoint_iff.mp hab
    exact subset_verts (h.shore hr hd (h.liveBoard hr (hc.forward.sub ha)) hk (subset_verts hdb hk')) hia
  obtain ⟨a,ha,_,hia,b,hb,_,hab,hbv⟩ := hg.route i hz ∅ (by simp)
  obtain ⟨j,hj,hj'⟩ := Finset.not_disjoint_iff.mp hbv
  have hdb := h.shore hr hd (h.liveBoard hr (hg.forward.sub hb)) hj (hu hj')
  obtain ⟨k,hk,hk'⟩ := Finset.not_disjoint_iff.mp hab
  exact subset_verts (h.shore hr hd (h.liveBoard hr (hg.forward.sub ha)) hk (subset_verts hdb hk')) hia
end Refit

end Fleet
end Liu757


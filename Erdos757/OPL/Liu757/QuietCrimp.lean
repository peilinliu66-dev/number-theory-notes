module

public import OPL.Liu757.Crimp

@[expose] public section

/-!
# No active credits survive the merge
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {C : Family α}

namespace Crimp

variable (h : Crimp O E C e x y z)
include h


lemma increase (hu : u ≠ x) : deg (project (fuse x y) C) u =
    (if u = y ∨ u ∈ e then 1 else 0) + deg (C.erase e) u := by
  rw [h.tip.pivot,←Finset.singleton_union,deg_union (by simp [h.fresh]),deg_single,
    fuse_add h.tip.tip]
  simp [hu]

lemma pre (u : α) : deg C u = (if u ∈ e then 1 else 0) + deg (C.erase e) u := by
  have he := deg_union (show Disjoint ({e}:Family α) (C.erase e) by simp) u
  rwa [Finset.singleton_union,Finset.insert_erase h.tip.edge,deg_single] at he

lemma quiet : L (O ∩ C.erase e) (project (fuse x y) C) = 0 := by
  by_contra hn
  obtain ⟨I,hi,hh⟩ := live_iff.mp (Nat.pos_of_ne_zero hn)
  have hf : Fits O C I := hi.mono (by
    intro f ht
    obtain ⟨ho,he⟩ := Finset.mem_inter.mp (Finset.mem_inter.mp ht).2
    exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp he).2,ho⟩)
  have hp : (pos C I).card ≤ (pos (project (fuse x y) C) I).card := by
    apply pos_change
    intro u hu
    have hv := hi.sub hu
    rw [h.room] at hv
    rw [h.increase (Finset.mem_erase.mp hv).1,h.pre u]
    split_ifs <;> first | omega | tauto
  have := h.full I hf
  unfold credit at hh
  omega

lemma last : deg (project (fuse x y) C) z = 1 := by
  rw [h.increase h.xz.symm]
  simpa only [h.yz.symm,false_or] using (h.pre z).symm.trans h.dz

lemma impossible : False := by
  have hg := h.top.ih _ _ h.smaller h.admiss h.quotient
  obtain ⟨g,hg'⟩ := pendant_iff.mpr h.last
  exact hg'.fails (by rw [h.any_size hg'.edge];omega) (hg.quiet h.rate h.quiet).2

end Crimp
end Liu757

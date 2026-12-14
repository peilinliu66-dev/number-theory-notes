module

public import OPL.Liu757.QuietCrimp

@[expose] public section

/-!
# A smallest separated side excludes the cubic high-potential alternative
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {C : Family α}

namespace Bicut

variable (h : Bicut O E v B C)
include h


lemma hidden (hl : ∀ x ∈ verts B, deg E x = 2) (I : Finset α) (hf : Fits O C I) :
    18 ≤ (pos C I).card := by
  have hu := h.high.toFailure.strict (hf.mono (Finset.inter_subset_inter h.flip.proper.1
    (Finset.Subset.refl _)))
  have hp := pos_diff h.flip.proper.1 I
  have hh : (pos (E \ C) I).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    rintro ⟨e,w⟩ hw
    obtain ⟨he,hi,hw⟩ := mem_pos.mp hw
    obtain ⟨he,hc⟩ := Finset.mem_sdiff.mp he
    have hv : v ∈ e := by
      by_contra hn
      exact hc (h.flip.contains he hn hw (hf.sub hi))
    have hd := h.terminal hl (mem_fan.mpr ⟨he,hv⟩) (hf.sub hi) hw
    have hh : 2 ≤ deg C w := (hf.high hi).trans (deg_subset Finset.inter_subset_left _)
    exact (by change deg C w = 1 at hd; omega)
  omega

lemma crimp (hl : ∀ x ∈ verts B, deg E x = 2) : False := by
  obtain ⟨e,f,g,hef,heg,hfg,hs⟩ := Finset.card_eq_three.mp h.site.fan_size
  have he : e ∈ fan E v := by simp [hs]
  have hf : f ∈ fan E v := by simp [hs]
  have hg : g ∈ fan E v := by simp [hs]
  obtain ⟨x,hx,hx',_⟩ := h.flip.single he
  obtain ⟨y,hy,hy',_⟩ := h.flip.single hf
  obtain ⟨z,hz,hz',_⟩ := h.flip.single hg
  obtain ⟨l,hp⟩ := pendant_iff.mpr (h.terminal hl he hx' hx)
  exact Crimp.impossible (O:=O) (C:=C) (E:=E) (e:=l) (x:=x) (y:=y) (z:=z)
    ⟨h.high,h.flip.proper,h.flip.piece,h.not_tiny (h.tiny hl),h.flip.one,hp,
      h.terminal hl hf hy' hy,h.terminal hl hg hz' hz,
      h.flip.unequal he hf hef hx hy hx',h.flip.unequal he hg heg hx hz hx',
      h.flip.unequal hf hg hfg hy hz hy',h.flip.repel hs (h.flip.cross hg) hx hy,
      h.hidden hl⟩

end Bicut

namespace Failure

variable (h : Failure O E)
include h

lemma exact : pot O E = 2 := by
  by_contra hn
  have hc : Crest O E := ⟨h,by have := h.cost;omega⟩
  obtain ⟨v,B,C,hb,hh⟩ := hc.smallest
  exact hb.crimp (hb.propagate hh)

lemma cutOff : ∃ e x, CutOff O E e x := by
  obtain ⟨x,_,hx⟩ := h.leaf h.exact
  obtain ⟨e,hp⟩ := pendant_iff.mpr hx
  exact ⟨e,x,hp,h⟩

end Failure
end Liu757

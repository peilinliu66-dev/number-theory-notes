module

public import OPL.Liu757.Prong

@[expose] public section

/-!
# The zero-score conclusion for low obstructions after deletion
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}

lemma Sharp.intact_or_quiet (h : Sharp O E) (hs : B ⊂ E) (hg : Good O B)
    (hd : (E \ B).card = 3) (hc : ∀ g ∈ E \ B, (g ∩ verts B).card ≤ 2) (hp : 2 ≤ pot O B) :
    (pot O B = 2 ∧ L O B = 0 ∧ PairCompatible B) ∨ (0 ≤ excess O B ∧ ∃ I ∈ layout O B, Intact O B I) := by
  have h₁ := h.compact hs.1
  have h₂ := h.compressed_pay hs.1
  have h₃ := Finset.card_le_card (compact_subset E O B)
  have h₄ : (ports E B).card ≤ _ := at_most hc
  rcases hg.bound with hv|hv
  · right
    have h0 : 0 ≤ excess O B := by unfold excess at *;omega
    refine ⟨h0,?_⟩
    by_contra! hn
    have hl : L O B = (layout O B).card := by
      have hm : L O B = (layout O B).card * 1 := Finset.sum_const_nat
        (fun I hi => ((chosen_scored hi).cases.resolve_left (hn _ hi)).2)
      rwa [Nat.mul_one] at hm
    have hs' : excess O B ≠ 2 := by
      intro hh
      have hh' : 0 < L O B := by unfold excess at *;omega
      obtain ⟨I,hi⟩ := Finset.card_pos.mp (show 0 < (layout O B).card by omega)
      exact hn I hi ((hg.tight hh hh').intact I (chosen_scored hi))
    have he : 1 ≤ excess O B := by unfold excess at *;omega
    have hm : (layout O B).card = 3 := by unfold excess at *;omega
    exact h.piece.no_can hs ((hg.three he).represent hm hd
      (fun I hi => (Nat.add_le_add_right (chosen_scored hi).2 1).trans
        (h.third_head hs.1 hi)) hc)
  exact Or.inl hv


def Guarded (O E D : Family α) : Prop :=
  ∀ x ∈ verts D, Admiss O (del E {x})

structure Calmed (O E Q : Family α) (Z : Finset α) (v : α) : Prop
    extends Wick O E Q Z v where
  cost' : pot O (del E {v}) = 2
  nil' : L O (del E {v}) = 0
  pc : PairCompatible (del E {v})

namespace Wick
variable (h : Wick O E Q Z v)
include h

lemma alternative : Calmed O E Q Z v ∨
    ∃ b, Wide O E (del E {v}) (fan E v) b v := by
  have hh := h.ih O _ (measure_lt h.lower) h.clear h.unit
  have hf := h.sharp.intact_or_quiet h.lower hh
    (by rw [inc_del];exact h.fan_size)
    (by rw [inc_del];exact fun e he => (h.two_hits e he).le) h.full.2.2
  refine hf.imp (fun hg => ⟨h,hg.1,hg.2.1,hg.2.2⟩) ?_
  rintro ⟨hs,I,_,hi,hI⟩
  obtain ⟨b,hb,rfl⟩ := hi.frame
  exact ⟨b,h.sharp,h.lin,h.here,rfl,rfl,h.full.2.1,h.fan_size,h.ordinary,
    h.small_challenge,h.full.2.2,hb,hI,hs⟩


lemma calm (hp : Planted E v D) (hs : D ⊆ E ∩ O) (hg : Guarded O E D)
    (hsize : 7 ≤ (verts D).card ∨ F7Free (E ∩ O)) : Calmed O E Q Z v := by
  have hd : ∀ i ∈ verts D, deg E i ≤ 3 :=
    fun i hi => h.small (verts_mono hp.sub hi) (hg i hi)
  apply h.alternative.resolve_right
  rintro ⟨b,hw⟩
  rcases hw.lists.blade with hk|hk
  · obtain ⟨φ,hi,hs',j,hj⟩ := hw.high_f7 hk
    have hc := hsize.resolve_right (fun hf => f7_iff.mp hf φ hi hs')
    have hu : verts D ⊆ Finset.univ.image φ := by
      intro x hx
      obtain ⟨i,he⟩ := f7_essential hi hs' (hg _ hx)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩
    have he : verts D = Finset.univ.image φ :=
      Finset.eq_of_subset_of_card_le hu (Finset.card_image_le.trans (by simpa using hc))
    have hv : φ j ∈ verts D := he ▸ Finset.mem_image_of_mem φ (Finset.mem_univ j)
    have := hd _ hv;omega
  obtain ⟨g,x,hx⟩ := hw.prong hk
  exact hw.reject_prong hx hs hp hd

end Wick

lemma Calmed.away (h : Calmed O E Q Z v) (he : e ∈ fan E v) (hx : x ∈ e) (hn : x ≠ v) :
    3 ≤ deg E x := by
  have hm : x ∈ verts (del E {v}) :=
    h.full.2.1.symm ▸ Finset.mem_sdiff.mpr ⟨subset_verts (mem_fan.mp he).1 hx,by simpa using hn⟩
  have hh := PairCompatible.not_tip h.pc hm (fun hg => h.large (del_subset _ _ hg))
  have := deg_pos (subset_verts he hx)
  have := deg_del_inc E {v} x
  unfold fan at *
  omega

end Liu757

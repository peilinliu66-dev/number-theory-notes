module

public import OPL.Liu757.Planted

@[expose] public section

/-!
# Cubic essential points on an obstruction with connected remainder
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


structure Wick (O E Q : Family α) (Z : Finset α) (v : α) : Prop extends Glow O E Q Z where
  cub : deg E v = 3
  here : v ∈ verts E
  clear : Admiss O (del E {v})
  unit : Piece (del E {v})

lemma Glow.wick (h : Glow O E Q Z) (hv : deg E v = 3) (ha : Admiss O (del E {v}))
    (hc : Planted E v D) : Wick O E Q Z v := by
  obtain ⟨P,hr⟩ := ha.clean.reduce
  have hf := ((h.point hc.here ha hr).full h.high hv).1
  exact ⟨h,hv,hc.here,ha,hc.pin h.piece h.large hr.toPacking hf hv⟩

namespace Wick
variable (h : Wick O E Q Z v)
include h

lemma lower : del E {v} ⊂ E :=
  pin_delete (Finset.singleton_subset_iff.mpr h.here) (Finset.singleton_nonempty _)

lemma fan_size : (fan E v).card = 3 := by rw [fan,inc_singleton,h.cub]

lemma full : fan E v ⊆ O ∧ verts (del E {v}) = verts E \ {v} ∧ 2 ≤ pot O (del E {v}) := by
  obtain ⟨P,hr⟩ := h.clear.clean.reduce
  obtain ⟨ht,ho,hs,hp⟩ := (h.toGlow.point h.here h.clear hr).full h.high h.cub
  rw [ht] at hs hp
  exact ⟨ho,hs,by have := h.high;omega⟩

lemma ordinary : fan E v ⊆ O := h.full.1

lemma two_hits (e : Finset α) (he : e ∈ fan E v) :
    (e ∩ verts (del E {v})).card = 2 := by
  obtain ⟨he',hv⟩ := mem_fan.mp he
  have ht : e ∩ verts (del E {v}) = e.erase v := by
    rw [h.full.2.1]
    ext x
    by_cases hh : x ∈ e
    · simp [hh,subset_verts he' hh]
    simp [hh]
  rw [ht]
  have := Finset.card_erase_add_one hv
  have := h.lin.card3 e (Finset.mem_inter.mpr ⟨he',h.ordinary he⟩)
  omega

lemma small_challenge : Challenge O (del E {v}) :=
  ⟨h.clear,h.unit,fun he => h.large (h.lower.1 he),
      fun _ _ hk => h.ih _ _ (hk.trans (measure_lt h.lower))⟩

lemma result : PairCompatible (del E {v}) ∨
    ∃ b, Wide O E (del E {v}) (fan E v) b v := by
  have hh := h.ih O _ (measure_lt h.lower) h.clear h.unit
  have hf := h.sharp.intact_or_pc h.lower hh
    (by rw [inc_del];exact h.fan_size)
    (by rw [inc_del];exact fun e he => (h.two_hits e he).le) h.full.2.2
  refine hf.imp_right ?_
  rintro ⟨hs,I,_,hi,hI⟩
  obtain ⟨b,hb,rfl⟩ := hi.frame
  exact ⟨b,h.sharp,h.lin,h.here,rfl,rfl,h.full.2.1,h.fan_size,h.ordinary,
    h.small_challenge,h.full.2.2,hb,hI,hs⟩

lemma marked_test (he : e ∈ fan E v) (h2 : ∀ x ∈ e, x ≠ v → deg E x = 2) : False := by
  obtain ⟨he',hv⟩ := mem_fan.mp he
  have h3 := h.lin.card3 e (Finset.mem_inter.mpr ⟨he',h.ordinary he⟩)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (e.erase v).card from by
    have := Finset.card_erase_add_one hv;omega)
  obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
  have ht : Border E v := ⟨h.cub,e,he',hv,x,hx,h2 x hx hne⟩
  obtain ⟨b,hw⟩ := h.result.resolve_left (ht.no_pair h.full.2.1 h.large)
  obtain ⟨i,hi⟩ := hw.all_touch e he
  obtain ⟨hi,hy⟩ := Finset.mem_filter.mp hi
  have hu : b.g i ∈ b.int := Finset.mem_image_of_mem _ hi
  have hd := (b.high hu).trans (deg_subset hw.on.sub _)
  have hb := h2 (b.g i) hy (fun hh => hw.away (hh ▸ hu))
  have hk := deg_del_inc E {v} (b.g i)
  have hp := deg_pos (subset_verts he hy)
  unfold fan at hp
  omega

end Wick
end Liu757

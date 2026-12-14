module

public import OPL.Liu757.Rim

@[expose] public section

/-!
# A borderline cubic vertex splits a high-potential obstruction
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


lemma not_del (E : Family α) (v : α) : v ∉ verts (del E {v}) :=
  Finset.disjoint_singleton_right.mp (verts_del_disjoint E {v})

abbrev fan (E : Family α) (v : α) := Inc E {v}
lemma mem_fan : e ∈ fan E v ↔ e ∈ E ∧ v ∈ e := by simp [fan,mem_inc]
lemma Border.no_pair (h : Border E v) (ht : verts (del E {v}) = verts E \ {v})
    (hl : ∀ {e}, e ∈ E → 2 ≤ e.card) : ¬ PairCompatible (del E {v}) := by
  intro hh
  obtain ⟨d,hd,hv,x,hx,hk⟩ := h.2
  have hvx : x ≠ v := by rintro rfl;have := h.1;omega
  have hx' : x ∈ verts (del E {v}) := by
    rw [ht]
    exact Finset.mem_sdiff.mpr ⟨subset_verts hd hx,by simpa using hvx⟩
  have hi := hh.not_tip hx' (fun h' => hl (del_subset _ _ h'))
  have hn := deg_pos (subset_verts (mem_fan.mpr ⟨hd,hv⟩) hx)
  have := deg_del_inc E {v} x
  unfold fan at hn
  omega

structure Site (O E : Family α) (v : α) : Prop where
  high : Crest O E
  rim : Border E v

namespace Site
variable (h : Site O E v)
include h

lemma here : v ∈ verts E := h.rim.here
lemma fan_size : (fan E v).card = 3 := by rw [fan,inc_singleton,h.rim.1]
lemma lower : del E {v} ⊂ E :=
  pin_delete (Finset.singleton_subset_iff.mpr h.here) (Finset.singleton_nonempty _)
lemma ordinary : fan E v ⊆ O := h.high.incident h.here h.rim.1
lemma room : verts (del E {v}) = verts E \ {v} ∧ 2 ≤ pot O (del E {v}) := by
  obtain ⟨P,hr⟩ := (h.high.piece.clean.mono h.lower.1).reduce
  obtain ⟨he,_,hs,hp⟩ := (h.high.toFailure.point h.here hr).full h.high.steep h.rim.1
  rw [he] at hs hp
  exact ⟨hs,by have := h.high.steep;omega⟩

lemma two_hits (e : Finset α) (he : e ∈ fan E v) :
    (e ∩ verts (del E {v})).card = 2 := by
  obtain ⟨he',hv⟩ := mem_fan.mp he
  have ht : e ∩ verts (del E {v}) = e.erase v := by
    rw [h.room.1]
    ext x
    by_cases hh : x ∈ e
    · simp [hh,subset_verts he' hh]
    simp [hh]
  rw [ht]
  have := Finset.card_erase_add_one hv
  have := h.high.size he'
  omega

lemma split : ∃ B C, B ≠ C ∧ total {B,C} = del E {v} ∧ Packing {B,C} := by
  obtain ⟨P,hr⟩ := (h.high.piece.clean.mono h.lower.1).reduce
  have hp := h.high.toFailure.point h.here hr
  have ht := (hp.full h.high.steep h.rim.1).1
  have hk : (E \ total P).card = 3 := by rw [ht,inc_del];exact h.fan_size
  have ha := h.high.sharp.strict_rows hr.toPacking hp.inside
    (Finset.card_pos.mp (by omega))
  have hl : P.card ≤ assignments E P := by
    have hh := Finset.sum_le_sum (s:=P) (fun _ hb => (seats_spec (hr.piece _ hb) E).1)
    simpa [assignments] using hh
  have h₀ : P.card ≠ 0 := by
    intro hh
    have hw := h.room.2
    rw [←ht,Finset.card_eq_zero.mp hh,total_empty] at hw
    simp [pot,potOn,verts,bill] at hw
  have h₁ : P.card ≠ 1 := by
    intro hh
    obtain ⟨B,rfl⟩ := Finset.card_eq_one.mp hh
    rw [total_singleton] at ht
    subst B
    have hu := hr.piece _ (Finset.mem_singleton_self _)
    have hg := h.high.toChallenge.sub h.lower hu
    obtain ⟨hs,I,_,hi,hI⟩ := (h.high.sharp.intact_or_pc h.lower hg
      (by rw [inc_del];exact h.fan_size)
      (by rw [inc_del];exact fun e he => (h.two_hits e he).le) h.room.2).resolve_left
      (h.rim.no_pair h.room.1 h.high.big)
    obtain ⟨b,hb,rfl⟩ := hi.frame
    have hc : Challenge O (del E {v}) :=
      ⟨h.high.admiss.mono h.lower.1,hu,fun he => h.high.big (h.lower.1 he),
        fun _ _ hl => h.high.ih _ _ (hl.trans (measure_lt h.lower))⟩
    have hw : Wide O E (del E {v}) (fan E v) b v :=
      ⟨h.high.sharp,h.high.admiss.ordinary.l3,h.here,rfl,rfl,h.room.1,
        h.fan_size,h.ordinary,hc,h.room.2,hb,hI,hs⟩
    obtain ⟨i,hi,h4⟩ := hw.four
    rcases h.high.degrees hi with hi|hi <;> omega
  obtain ⟨B,C,hbc,rfl⟩ := Finset.card_eq_two.mp (show P.card = 2 by omega)
  exact ⟨_,_,hbc,ht,hr.toPacking⟩
end Site
end Liu757

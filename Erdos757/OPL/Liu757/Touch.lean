module

public import OPL.Liu757.Outside

@[expose] public section

/-!
# Cubic, connected: every one of the three links contacts the old interior
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}

open Block

lemma Sharp.nil (h : Sharp O E) : L O E = 0 := by
  by_contra hn
  obtain ⟨I,hf,hc⟩ := live_iff.mp (Nat.pos_of_ne_zero hn)
  have := h.strict hf
  unfold credit at hc
  omega

lemma Challenge.goods (h : Challenge O B) (hm : measure M < measure B)
    (ha : Admiss Q M) (hr : Reduces M P) : ∀ A ∈ P, Good Q A := by
  intro A hh
  have hs := (sub_total hh).trans hr.sub
  have hv := Finset.card_le_card (verts_mono hs)
  have he := Finset.card_le_card hs
  exact h.ih _ _ (by unfold measure at *;omega) (ha.mono hs) (hr.piece _ hh)

namespace Wide

variable (h : Wide O E B F b v)
include h


lemma lost_bound (he : e ∈ F) (he' : b.read e = ∅) (V : Finset α)
    (hv : Disjoint V ({v} ∪ b.int)) :
    (pos E V).card ≤ (pos (del E ({v} ∪ b.int) ∪ {e,insert v b.ext}) V).card + 1 := by
  have hF := h.clash_inc he he'
  have left : (e \ ({v} ∪ b.int)).card = 2 := by
    have heq : e \ ({v} ∪ b.int) = e.erase v := by
      ext x
      by_cases hh : x ∈ e
      · simp [hh,Finset.disjoint_left.mp (empty_away he') hh]
      simp [hh]
    rw [heq]
    have := Finset.card_erase_add_one (h.hub he)
    rw [h.edge he] at this
    omega
  have right : (insert v b.ext \ ({v} ∪ b.int)).card = 2 := by
    have heq : insert v b.ext \ ({v} ∪ b.int) = b.ext := by
      ext x
      by_cases hh : x ∈ b.ext
      · have hn : x ≠ v := by intro hh';subst x;exact h.root hh
        simp [hh,hn,Finset.disjoint_left.mp b.disj hh]
      simp [hh]
    rw [heq,b.two]
  apply adjoint_price hF.apart _ _ hv
  intro W hw
  apply price_all _ Finset.sdiff_disjoint (priced_pair hF.ne left right) (h.pay_deg he he') hw
  intro I hi
  refine bound_all ?_ ?_ hi
  · intro g hg
    rw [h.charged] at hg
    rcases Finset.mem_union.mp hg with hg|hg
    · exact (h.edge hg).le
    exact (b.row_size hg).le
  rw [h.nine]
  have := h.pressure
  omega

lemma lighter (he : e ∈ F) (he' : b.read e = ∅) :
    measure (del E ({v} ∪ b.int) ∪ {e,insert v b.ext}) < measure B := by
  have hf := h.clash_inc he he'
  have hv := Finset.card_le_card hf.ext
  rw [Finset.card_insert_of_notMem hf.fresh,h.cleared] at hv
  have hm := inc_card_add_del B b.int
  rw [h.on.intact h.intact,b.six] at hm
  have hn := verts_del_card h.on.inside
  rw [b.seven] at hn
  unfold measure
  rw [Finset.card_union_of_disjoint hf.apart,h.cleared,Finset.card_insert_of_notMem
    (by simpa using hf.ne),Finset.card_singleton]
  omega

lemma all_touch (e : Finset α) (he : e ∈ F) : (b.read e).Nonempty := by
  by_contra hn
  have he' := Finset.not_nonempty_iff_eq_empty.mp hn
  have hf := h.clash_inc he he'
  have hm := h.lighter he he'
  have hp := hf.patch (h.member he) (by simp) h.rooted.le
    (by rw [h.cleared];exact h.small.admiss.mono (del_subset ..))
    h.lin (hm.trans (measure_lt h.sub)) (h.pay_deg he he')
  obtain ⟨P,hr⟩ := hf.covered.reduce
  have hu : del E ({v} ∪ b.int) ⊂ E := by
    rw [h.cleared];exact h.on.remainder.trans h.sub
  have hL := hf.ledger h.sharp.piece h.sharp.nil hu hp hr
    (h.small.goods hm hp.admiss hr) (h.lost_bound he he')
  have h₂ := hL.two le_rfl
  have hk := hf.price (h.member he) h.lin
  have ha : fee (patchLabel O E ({v} ∪ b.int) e) (insert v b.ext) ≤ 3 := by
    unfold fee
    rw [h.rooted]
    split_ifs <;> first | decide | contradiction
  have := h.ground
  omega

theorem lists : Obstruct b.t (F.image b.read) := h.exceptional h.all_touch

end Wide
end Liu757

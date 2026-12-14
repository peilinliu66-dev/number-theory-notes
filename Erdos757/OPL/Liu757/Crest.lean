module

public import OPL.Liu757.Stub

@[expose] public section

/-!
# Pair endpoints and possible degrees above the threshold
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}

lemma Challenge.point (h : Challenge O E) (hs : Sharp O E) (hp : 2 ≤ pot O E)
    (hx : x ∈ verts E) (hr : Reduces (del E {x}) P) : Point O E P x := by
  have hi := reduces_inside hr
    (pin_delete (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty _))
  exact ⟨⟨hs,hr.toPacking,hi,fun B hb => h.sub (hi _ hb) (hr.piece _ hb)⟩,
    hx,h.admiss.size,hp,hr⟩

lemma PairCompatible.not_tip (hc : PairCompatible E) (hx : x ∈ verts E)
    (hh : ∀ {e}, e ∈ E → 2 ≤ e.card) : 2 ≤ deg E x := by
  have hd := deg_pos hx
  by_contra! hn
  obtain ⟨e,he⟩ := pendant_iff.mpr (show deg E x = 1 by omega)
  exact he.fails (hh he.edge) hc

lemma Point.pair (h : Point O E P x) (he : e ∈ E) (hx : x ∈ e) (hc : e.card = 2)
    (hd : 2 ≤ deg E x) :
    pot O E = 2 ∧ deg E x = 2 ∧ ∀ f ∈ E, x ∈ f → f ≠ e → f ∈ O := by
  have he' : e ∈ rejected E P := h.incident (mem_inc.mpr ⟨he,by simpa using hx⟩)
  have hl := h.lower
  have hv := h.prior
  have hb := h.cost
  have hp := h.price'
  have hl' := Finset.sum_erase_add _ (penalty O) he'
  have hd' : penalty O e = 14 := by rw [penalty,fee_pair O hc,hc];decide
  rw [hd'] at hl'
  have ht : ∀ g ∈ (rejected E P).erase e, g.card ≤ 3 :=
    fun g hg => h.tiny g (Finset.mem_erase.mp hg).2
  have hn := loss_zero ht O
  unfold loss at hn hp
  refine ⟨by omega,by omega,?_⟩
  intro f hf hy hne
  exact loss_ordinary ht (by unfold loss;omega) (Finset.mem_erase.mpr
    ⟨hne,h.incident (mem_inc.mpr ⟨hf,by simpa using hy⟩)⟩)

lemma Challenge.pair (h : Challenge O E) (hs : Sharp O E) (hp : 2 ≤ pot O E)
    (he : e ∈ E) (hx : x ∈ e) (hc : e.card = 2) (hd : 2 ≤ deg E x) :
    pot O E = 2 ∧ deg E x = 2 ∧ ∀ f ∈ E, x ∈ f → f ≠ e → f ∈ O := by
  obtain ⟨P,hr⟩ := (h.piece.clean.mono (del_subset E {x})).reduce
  exact (h.point hs hp (subset_verts he hx) hr).pair he hx hc hd

structure Crest (O E : Family α) : Prop extends Failure O E where
  steep : 3 ≤ pot O E

namespace Crest

variable (h : Crest O E)
include h

lemma degrees (hx : x ∈ verts E) : deg E x = 2 ∨ deg E x = 3 := by
  have hl := deg_pos hx
  have hh := (h.toFailure.degrees hx).2 h.steep
  by_contra! hn
  obtain ⟨e,he⟩ := pendant_iff.mpr (show deg E x = 1 by omega)
  have hp := (CutOff.exact (O:=O) ⟨he,h.toFailure⟩).1
  have := h.steep
  omega

lemma size (he : e ∈ E) : e.card = 3 := by
  have hi := h.admiss.size _ he
  have hj := h.big he
  obtain ⟨x,hx⟩ := h.piece.clean e he
  have hk := h.degrees (subset_verts he hx)
  by_contra hn
  have hp := (h.toChallenge.pair h.sharp h.cost he hx (by omega) (by omega)).1
  have := h.steep
  omega

lemma incident (hx : x ∈ verts E) (hd : deg E x = 3) : Inc E {x} ⊆ O := by
  obtain ⟨P,hr⟩ := (h.piece.clean.mono (del_subset E {x})).reduce
  exact ((h.toFailure.point hx hr).full h.steep hd).2.1

end Crest
end Liu757

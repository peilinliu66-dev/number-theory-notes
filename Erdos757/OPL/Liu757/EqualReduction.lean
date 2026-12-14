module

public import OPL.Liu757.Completions

@[expose] public section

/-!
# Equality after deleting a scored block
The use of all available points simplifies the bookkeeping: the
reduction has every exterior vertex even before we use the tight bound.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a b : Frame α} {u v i l : α}


structure Peel (O E : Family α) (a : Frame α) (B : Family α) : Prop where
  ch : Challenge O E
  tight : excess O E = 2
  live : 0 < credit E a.int
  frame : a.On O E
  sub : B ⊆ del E a.int
  same : τ B = τ (del E a.int)
  piece : Piece B

lemma Challenge.all_outer (h : Challenge O E) (ha : Scored O E I)
    (h0 : 0 ≤ excess O E) (hs : B ⊆ del E I) (hm : τ B = τ (del E I)) :
    verts B = verts E \ I := by
  apply Finset.Subset.antisymm
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨verts_mono (hs.trans (del_subset ..)) hx,
      Finset.disjoint_left.mp (verts_del_disjoint E I) (verts_mono hs hx)⟩
  intro x hx
  obtain ⟨he,hi⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨T,ht,hxt⟩ := h.available_one ha h0 he hi
  exact Minimum.sub (E:=B) ⟨ht.1.mono hs,ht.2.trans hm.symm⟩ hxt

lemma Challenge.peel (h : Challenge O E) (hx : excess O E = 2) (ha : a.On O E)
    (hl : 0 < credit E a.int) : ∃ B, Peel O E a B := by
  obtain ⟨P,hp⟩ := (h.piece.clean.mono (del_subset E a.int)).reduce
  have he := h.all_outer ⟨ha.fits,hl⟩ (by omega) hp.sub hp.same
  have hn : P.Nonempty := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < a.ext.card by rw [a.two];decide)
    have hu : x ∈ verts (total P) := he.symm ▸ (Finset.mem_sdiff.mpr
      ⟨ha.ends hx,Finset.disjoint_left.mp a.disj hx⟩)
    obtain ⟨e,hee,_⟩ := mem_verts.mp hu
    obtain ⟨B,hb,_⟩ := mem_total.mp hee
    exact ⟨B,hb⟩
  have hI := ha.fits.singleton
  have hs := ha.remainder
  have hr := h.account hs hp hn hI ((pin_layout hI (by simp [verts])).mono_right
    (verts_mono hp.sub))
  rw [score,Finset.sum_singleton] at hr
  have hf := ha.fits.four
  have hw := pin_links h.piece.clean a.int
  have hi := pin_pos h.admiss a.int
  have hg := ha.drop hl h.piece
  have hpot := pot_del O ha.inside
  rw [a.seven] at hpot
  have hb := bill_lower O (Inc E a.int)
  have hm := bill_lower O (del E a.int \ total P)
  have hne := Finset.card_pos.mpr hn
  have hx' : P.card = 1 := by
    unfold excess at hx
    unfold credit at hl hr
    omega
  obtain ⟨B,rfl⟩ := Finset.card_eq_one.mp hx'
  exact ⟨B,h,hx,hl,ha,by simpa using hp.sub,by simpa using hp.same,hp.piece B (by simp)⟩

namespace Peel

variable (h : Peel O E a B)
include h

lemma proper : B ⊂ E := Finset.ssubset_of_subset_of_ssubset h.sub h.frame.remainder
lemma disjoint : Disjoint (verts B) a.int :=
  (verts_del_disjoint ..).mono_left (verts_mono h.sub)

lemma ground : verts B = verts E \ a.int :=
  h.ch.all_outer ⟨h.frame.fits,h.live⟩ (by rw [h.tight];decide) h.sub h.same

lemma outside (hv : x ∈ verts E) (hx : x ∉ a.int) : x ∈ verts B := by
  rw [h.ground]
  exact Finset.mem_sdiff.mpr ⟨hv,hx⟩

lemma ends : a.ext ⊆ verts B := fun _ hx => h.outside (h.frame.ends hx)
  (Finset.disjoint_left.mp a.disj hx)

lemma delta : τ E = τ B + 3 := by
  rw [h.same]
  exact h.frame.drop h.live h.ch.piece

lemma value : pot O B = pot O E - 13 + (bill O (E \ B) : ℤ) := by
  have hk := pot_sub O h.proper.1
  rw [h.ground,Finset.sdiff_sdiff_eq_self h.frame.inside,a.seven,h.delta] at hk
  omega

lemma gone : a.rows ⊆ E \ B := fun _ he => Finset.mem_sdiff.mpr
  ⟨h.frame.sub he,fun hb => a.touch he (mem_del.mp (h.sub hb)).2⟩

lemma good : Good O B := h.ch.sub h.proper h.piece


end Peel

end Liu757

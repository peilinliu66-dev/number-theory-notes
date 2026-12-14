module

public import OPL.Liu757.SprigFinal

@[expose] public section

/-!
# A genuine obstruction, degree bounds and essential cubic deletions
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}

namespace Glow

variable (h : Glow O E Q Z)
include h


lemma new_bill : bill O E + 1 = bill Q E := by
  have ho : fee O Z = 2 := by simp [fee,h.triple,h.turn]
  have hq : fee Q Z = 3 := by simp [fee,h.triple,h.red]
  have hh : bill O (E.erase Z) = bill Q (E.erase Z) := by
    apply Finset.sum_congr rfl
    intro g hg
    simp [fee,h.turn,(Finset.mem_erase.mp hg).1]
  unfold bill at hh ⊢
  rw [←Finset.add_sum_erase _ _ h.mark,←Finset.add_sum_erase E (fee Q) h.mark,ho,hq,hh]
  omega

lemma raise : pot O E = pot Q E + 1 := by
  have := h.new_bill
  unfold pot potOn
  omega

lemma high : 3 ≤ pot O E := by rw [h.raise];have := h.cost;omega

lemma mute : L O E = 0 := by
  unfold L score
  apply Finset.sum_eq_zero
  intro I hi
  have := h.sharp.strict ((chosen O E).1.fits _ hi)
  unfold credit
  omega

lemma obstructed : ¬ InQ (E ∩ O) := by
  intro ho
  have hc : Challenge O E :=
    ⟨⟨h.piece.clean,h.admiss.size,ho⟩,h.piece,h.large,h.ih⟩
  have hp := h.high
  have hz := h.mute
  have hh : ¬Good O E := by
    intro hg
    rcases hg.bound with hb|⟨hb,_⟩
    · unfold excess at hb
      omega
    omega
  have := (hc.failure hh).exact
  omega

lemma point (hx : x ∈ verts E) (ha : Admiss O (del E {x})) (hr : Reduces (del E {x}) P) :
    Point O E P x := by
  have hi := reduces_inside hr
    (pin_delete (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty _))
  exact ⟨⟨h.sharp,hr.toPacking,hi,fun B hb => h.ih O B (measure_lt (hi B hb))
      (ha.mono ((sub_total hb).trans hr.sub)) (hr.piece _ hb)⟩,
    hx,h.admiss.size,by have := h.high;omega,hr⟩

lemma old_point (hx : x ∈ verts E) (hr : Reduces (del E {x}) P) :
    Point Q E P x := by
  have hi := reduces_inside hr
    (pin_delete (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty _))
  exact ⟨⟨h.original,hr.toPacking,hi,fun B hb => h.toChallenge.sub (hi _ hb) (hr.piece _ hb)⟩,
    hx,h.admiss.size,h.cost,hr⟩

lemma degree (hx : x ∈ verts E) : deg E x ≤ 4 := by
  obtain ⟨P,hr⟩ := (h.piece.clean.mono (del_subset E {x})).reduce
  exact (h.old_point hx hr).degrees.1

lemma small (hx : x ∈ verts E) (ha : Admiss O (del E {x})) : deg E x ≤ 3 := by
  obtain ⟨P,hr⟩ := ha.clean.reduce
  exact ((h.point hx ha hr).degrees.2 h.high).1

lemma cover (hx : x ∈ Z) : Admiss O (del E {x}) := by
  refine ⟨h.piece.clean.mono (del_subset ..),
     fun _ hg => h.admiss.size _ (del_subset _ _ hg),h.admiss.ordinary.mono ?_⟩
  intro g hg
  obtain ⟨hg,ho⟩ := Finset.mem_inter.mp hg
  refine Finset.mem_inter.mpr ⟨del_subset _ _ hg,h.tagged ho ?_⟩
  rintro rfl
  exact Finset.disjoint_left.mp (mem_del.mp hg).2 hx (by simp)

end Glow
end Liu757

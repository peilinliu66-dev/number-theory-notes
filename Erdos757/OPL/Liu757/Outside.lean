module

public import OPL.Liu757.WideFaces
public import OPL.Liu757.Refund

@[expose] public section

/-!
# Outside links at a single cubic block
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}

open Block

namespace Wide

variable (h : Wide O E B F b v)
include h


lemma root : v ∉ b.ext := fun hv => h.avoid (h.on.ends hv)

lemma rooted : (insert v b.ext).card = 3 := by
  rw [Finset.card_insert_of_notMem h.root,b.two]

lemma cleared : del E ({v} ∪ b.int) = del B b.int := by
  rw [←del_del,h.far]

lemma charged : Inc E ({v} ∪ b.int) = F ∪ b.rows := by
  rw [←inc_del,h.cleared,←h.on.intact h.intact,←inc_del,h.out]
  ext e
  have hx : e ∈ B → e ∈ E := fun _h => h.sub.1 _h
  have hp : e ∈ del B b.int → e ∈ B := fun _h => del_subset _ _ _h
  simp only [Finset.mem_sdiff,Finset.mem_union]
  tauto

lemma apart : Disjoint F b.rows := by
  rw [h.out]
  exact Finset.sdiff_disjoint.mono_right h.on.sub

lemma nine : (Inc E ({v} ∪ b.int)).card = 9 := by
  rw [h.charged,Finset.card_union_of_disjoint h.apart,h.cubic,b.six]

lemma pressure : 22 ≤ (pos (Inc E ({v} ∪ b.int)) ({v} ∪ b.int)).card := by
  rw [pos_inc,pos_add _ (Finset.disjoint_singleton_left.mpr h.away),pos_singleton,
    ←inc_singleton,h.near,h.cubic]
  exact Nat.add_le_add_left (h.sharp.strict (h.on.fits.mono
    (Finset.inter_subset_inter h.sub.1 (Finset.Subset.refl _)))) 3

lemma ground : 1 ≤ pot O (del E ({v} ∪ b.int)) := by
  rw [h.cleared]
  have hp := pot_sub O (del_subset B b.int)
  rw [inc_del,h.on.intact h.intact,h.small.admiss.bill_ordinary h.on,b.six] at hp
  have ht := h.on.drop (by rw [h.intact]; decide) h.small.piece
  have hv := verts_del_card h.on.inside
  rw [b.seven] at hv
  have hs := Finset.card_sdiff_add_card_eq_card (verts_mono (del_subset B b.int))
  have := h.val
  omega

omit h in
lemma empty_away (he : b.read e = ∅) : Disjoint e b.int :=
  Finset.disjoint_iff_inter_eq_empty.mpr (by rw [←b.read_eq,he,Finset.image_empty])

lemma clash_inc (he : e ∈ F) (he' : b.read e = ∅) :
    Flare (del E ({v} ∪ b.int)) v e (insert v b.ext) := by
  rw [h.cleared]
  have hh : (insert v b.ext).erase v = b.ext := Finset.erase_insert h.root
  refine ⟨h.small.piece.clean.mono (del_subset ..),
    fun hx => h.avoid (verts_mono (del_subset ..) hx),h.hub he,by simp,?_,?_,?_,?_⟩
  · intro x hx
    rw [hh] at hx
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨hne,hxe⟩ := Finset.mem_erase.mp hx
      exact h.ready (h.off he hxe hne) (Finset.disjoint_left.mp (empty_away he') hxe)
    exact h.avail hx
  · exact Finset.card_pos.mp (by have := Finset.card_erase_add_one (h.hub he)
                                 rw [h.edge he] at this
                                 omega)
  · rw [hh];exact Finset.card_pos.mp (by rw [b.two];decide)
  rw [hh]
  exact h.clash he he'

lemma pay_deg (he : e ∈ F) (he' : b.read e = ∅) (x : α) (hx : x ∉ {v} ∪ b.int) :
    deg {e,insert v b.ext} x ≤ deg (Inc E ({v} ∪ b.int)) x := by
  have hn : x ≠ v := fun heq => hx (by simp [heq])
  have hd : Disjoint ({e} : Family α) {insert v b.ext} := by simp [(h.clash_inc he he').ne]
  rw [h.charged,deg_union h.apart,←Finset.singleton_union,deg_union hd]
  refine Nat.add_le_add (deg_subset (Finset.singleton_subset_iff.mpr he) _) ?_
  rw [deg_single]
  split
  · rename_i hh
    exact deg_pos (b.vext ((Finset.mem_insert.mp hh).resolve_left hn))
  exact Nat.zero_le _

end Wide
end Liu757

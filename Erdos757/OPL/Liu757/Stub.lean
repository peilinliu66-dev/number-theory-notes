module

public import OPL.Liu757.Pendant

@[expose] public section

/-!
# Shortening the pendant edge, without adding a new edge label
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}

def stub (E : Family α) (e : Finset α) (x : α) : Family α := insert (e.erase x) (E.erase e)

structure CutOff (O E : Family α) (e : Finset α) (x : α) : Prop extends Pendant E e x where
  fail : Failure O E

namespace CutOff

variable (h : CutOff O E e x)
include h

lemma size : e.card = 3 := h.triple h.fail.toRisk

lemma pair : (e.erase x).card = 2 := by
  have := Finset.card_erase_add_one h.tip
  rw [h.size] at this;omega

lemma fresh : e.erase x ∉ E := by
  intro he
  have ht := h.fail.piece.no_nesting he h.edge (Finset.erase_subset ..)
  have := h.pair
  rw [ht,h.size] at this
  contradiction

lemma via : ∃ y ∈ e.erase x, project (fuse x y) E = stub E e x := by
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (e.erase x).card by rw [h.pair];decide)
  exact ⟨y,hy,by rw [h.pivot,fuse_add h.tip,Finset.insert_eq_of_mem hy,stub]⟩

lemma cost : τ (stub E e x) = τ E := by
  obtain ⟨y,hy,hp⟩ := h.via
  rw [←hp]
  exact fuse_tau h.fail.piece.clean (h.lonely (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1)

lemma piece : Piece (stub E e x) := by
  obtain ⟨y,_,hp⟩ := h.via
  rw [←hp]
  exact project_piece _ h.fail.piece (by rw [hp,h.cost])

lemma room : verts (stub E e x) = (verts E).erase x := by
  obtain ⟨y,hy,hp⟩ := h.via
  obtain ⟨hn,hy⟩ := Finset.mem_erase.mp hy
  rw [←hp,h.vtx (subset_verts h.edge hy) hn]

lemma slots : (stub E e x).card = E.card := by
  rw [stub,Finset.card_insert_of_notMem (fun hh => h.fresh (Finset.mem_erase.mp hh).2),
    Finset.card_erase_add_one h.edge]

lemma smaller : measure (stub E e x) < measure E := by
  rw [measure,measure,h.room,h.slots]
  have := Finset.card_erase_add_one h.here;omega

lemma regular : stub E e x ∩ (O.erase (e.erase x)) ⊆ E ∩ O := by
  intro g hg
  obtain ⟨hg,ho⟩ := Finset.mem_inter.mp hg
  obtain ⟨hn,ho⟩ := Finset.mem_erase.mp ho
  exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp ((Finset.mem_insert.mp hg).resolve_left hn)).2,ho⟩

lemma admiss : Admiss (O.erase (e.erase x)) (stub E e x) := by
  refine ⟨h.piece.clean,?_,h.fail.admiss.ordinary.mono h.regular⟩
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl|hg
  · rw [h.pair];decide
  exact h.fail.admiss.size _ (Finset.mem_erase.mp hg).2

lemma same (hy : y ≠ x) : deg (stub E e x) y = deg E y := by
  have hh : Disjoint ({e.erase x} : Family α) (E.erase e) := by simp [h.fresh]
  have hh' : Disjoint ({e} : Family α) (E.erase e) := by simp
  have hk := deg_union hh' y
  rw [Finset.singleton_union,Finset.insert_erase h.edge,deg_single] at hk
  rw [stub,←Finset.singleton_union,deg_union hh,deg_single,hk]
  simp [hy]

lemma strict : Sharp (O.erase (e.erase x)) (stub E e x) := by
  refine ⟨h.piece,?_⟩
  intro I hi
  apply (h.fail.strict (hi.mono h.regular)).trans
  apply pos_change
  intro y hy
  have hh := hi.sub hy
  rw [h.room] at hh
  exact (h.same (Finset.mem_erase.mp hh).1).ge

lemma price :
    pot (O.erase (e.erase x)) (stub E e x) = pot O E + fee O e - 2 := by
  have ht : bill (O.erase (e.erase x)) (E.erase e) = bill O (E.erase e) := by
    apply bill_agree
    intro g hg
    have hn : g ≠ e.erase x := by rintro rfl;exact h.fresh (Finset.mem_erase.mp hg).2
    simp [hn]
  have hb : bill (O.erase (e.erase x)) (stub E e x) = 4 + bill O (E.erase e) := by
    rw [stub,←Finset.singleton_union,bill_add _ (by simp [h.fresh]),ht]
    simp [bill,h.pair,fee]
  have hc := Finset.sum_erase_add _ (fee O) h.edge
  have hn := Finset.card_erase_add_one h.here
  unfold pot potOn
  rw [h.room,h.cost,hb]
  unfold bill
  omega

lemma exact : pot O E = 2 ∧ e ∈ O ∧ pot (O.erase (e.erase x)) (stub E e x) = 2 ∧
    PairCompatible (stub E e x) := by
  have hg := h.fail.ih _ _ h.smaller h.admiss h.piece
  have hp := h.price
  have := h.fail.cost
  have := (fee_range O e).1
  obtain ⟨hk,hc⟩ := hg.quiet (by omega) h.strict.nil
  refine ⟨by omega,?_,hk,hc⟩
  by_contra hn
  rw [fee_mark h.size hn] at hp;omega

end CutOff
end Liu757

module

public import OPL.Liu757.NoCrest

@[expose] public section

/-!
# The two ordinary arms opposite the deleted leaf
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


structure Arm (O E : Family α) (e : Finset α) (x y : α) (f : Finset α) : Prop where
  cut : CutOff O E e x
  root : y ∈ e.erase x
  side : Pendant (E.erase e) f y
  regular : f ∈ O

namespace CutOff
variable (h : CutOff O E e x)
include h

lemma test : Challenge (O.erase (e.erase x)) (stub E e x) :=
  h.fail.under h.smaller h.admiss h.piece (by rw [h.slots]; exact h.fail.many)

lemma extract (hy : y ∈ e.erase x) : ∃ f, Arm O E e x y f := by
  have hp : e.erase x ∈ stub E e x := Finset.mem_insert_self _ _
  have hd := h.exact.2.2.2.not_tip (subset_verts hp hy) h.test.large
  obtain ⟨_,hd,ho⟩ := h.test.pair h.strict h.exact.2.2.1.ge hp hy h.pair hd
  rw [h.same (Finset.mem_erase.mp hy).1] at hd
  have HH := deg_union (show Disjoint ({e}:Family α) (E.erase e) by simp) y
  rw [Finset.singleton_union,Finset.insert_erase h.edge,deg_single,
    if_pos (Finset.mem_erase.mp hy).2] at HH
  obtain ⟨f,hf⟩ := pendant_iff.mpr (show deg (E.erase e) y = 1 by omega)
  have hh := ho f (Finset.mem_insert_of_mem hf.edge) hf.tip
    (fun hn => h.fresh (hn ▸ (Finset.mem_erase.mp hf.edge).2))
  exact ⟨f,h,hy,hf,(Finset.mem_erase.mp hh).2⟩

end CutOff

namespace Arm
variable (h : Arm O E e x y f)
include h

lemma member : f ∈ E := (Finset.mem_erase.mp h.side.edge).2
lemma apart : f ≠ e := (Finset.mem_erase.mp h.side.edge).1
lemma regular' : f ∈ E ∩ O := Finset.mem_inter.mpr ⟨h.member,h.regular⟩
lemma triple : f.card = 3 := h.cut.fail.admiss.ordinary.l3.card3 f h.regular'
lemma two : (f.erase y).card = 2 := by
  have := Finset.card_erase_add_one h.side.tip
  rw [h.triple] at this;omega

lemma away : Disjoint e (f.erase y) := by
  rw [Finset.disjoint_left]
  intro u hu huf
  obtain ⟨hne,huf⟩ := Finset.mem_erase.mp huf
  have hs : ({u,y}:Finset α) ⊆ f ∩ e :=
    Finset.insert_subset (Finset.mem_inter.mpr ⟨huf,hu⟩) (Finset.singleton_subset_iff.mpr
      (Finset.mem_inter.mpr ⟨h.side.tip,(Finset.mem_erase.mp h.root).2⟩))
  have hc := (Finset.card_le_card hs).trans
    (h.cut.fail.admiss.ordinary.l3.linear f h.regular' e
      (Finset.mem_inter.mpr ⟨h.cut.edge,h.cut.exact.2.1⟩) h.apart)
  rw [Finset.card_pair hne] at hc
  contradiction

lemma meeting (hz : z ∈ e) (hf : z ∈ f) : z = y := by
  by_contra hn
  exact Finset.disjoint_left.mp h.away hz (Finset.mem_erase.mpr ⟨hn,hf⟩)

end Arm

structure Braces (O E : Family α) (e : Finset α) (x y z : α) (f g : Finset α) : Prop where
  left : Arm O E e x y f
  right : Arm O E e x z g
  yz : y ≠ z

theorem Failure.braces (h : Failure O E) : ∃ e x y z f g, Braces O E e x y z f g := by
  obtain ⟨e,x,hc⟩ := h.cutOff
  obtain ⟨y,z,hne,he⟩ := Finset.card_eq_two.mp hc.pair
  obtain ⟨f,hf⟩ := hc.extract (show y ∈ e.erase x by simp [he])
  obtain ⟨g,hg⟩ := hc.extract (show z ∈ e.erase x by simp [he])
  exact ⟨_,_,_,_,_,_,hf,hg,hne⟩

end Liu757

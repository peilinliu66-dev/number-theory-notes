module

public import OPL.Liu757.Braces

@[expose] public section

/-!
# Contacts of the two arms and the identifying deletion
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


def sleeve (f g : Finset α) (y z : α) := f.erase y ∪ g.erase z

namespace Braces
variable (h : Braces O E e x y z f g)
include h

lemma cut : CutOff O E e x := h.left.cut
lemma fail : Failure O E := h.cut.fail
lemma flip : Braces O E e x z y g f := ⟨h.right,h.left,h.yz.symm⟩
lemma root : y ∈ e := (Finset.mem_erase.mp h.left.root).2
lemma fg : f ≠ g := by
  intro he
  exact h.yz (h.right.meeting h.root (he ▸ h.left.side.tip))

lemma pair : e.erase x = {y,z} := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
    (Finset.insert_subset h.left.root (Finset.singleton_subset_iff.mpr h.right.root))
  rw [h.cut.pair,Finset.card_pair h.yz]

lemma three : 3 ≤ (sleeve f g y z).card := by
  have hi : f.erase y ∩ g.erase z ⊆ f ∩ g :=
    Finset.inter_subset_inter (Finset.erase_subset ..) (Finset.erase_subset ..)
  have hc := (Finset.card_le_card hi).trans
    (h.fail.admiss.ordinary.l3.linear _ h.left.regular' _ h.right.regular' h.fg)
  have ht := Finset.card_union_add_card_inter (f.erase y) (g.erase z)
  rw [h.left.two,h.right.two] at ht
  unfold sleeve
  omega

lemma away : Disjoint e (sleeve f g y z) :=
  Finset.disjoint_union_right.mpr ⟨h.left.away,h.right.away⟩

lemma region : sleeve f g y z ⊆ verts E :=
  Finset.union_subset ((Finset.erase_subset ..).trans (subset_verts h.left.member))
    ((Finset.erase_subset ..).trans (subset_verts h.right.member))

lemma hit (hU : u ∈ sleeve f g y z) : u ∈ f ∨ u ∈ g :=
  (Finset.mem_union.mp hU).imp (fun hu => (Finset.mem_erase.mp hu).2)
    (fun hu => (Finset.mem_erase.mp hu).2)

lemma arm (hu : u ∈ f) (hn : u ∉ e) : u ∈ sleeve f g y z :=
  Finset.mem_union_left _ (Finset.mem_erase.mpr
    ⟨fun heq => hn (heq.symm ▸ h.root),hu⟩)

lemma choices (he : I ∈ E) (hu : u ∈ I) (hv : u ∈ e) :
    I = e ∨ I = f ∨ I = g := by
  by_cases hn : I = e
  · exact Or.inl hn
  by_cases hx : u = x
  · exact .inl (h.cut.only he (hx ▸ hu))
  have ht := Finset.mem_erase.mpr ⟨hx,hv⟩
  rw [h.pair] at ht
  rcases Finset.mem_insert.mp ht with rfl|ht
  · exact .inr (.inl (h.left.side.only (Finset.mem_erase.mpr ⟨hn,he⟩) hu))
  rw [Finset.mem_singleton.mp ht] at hu
  exact .inr (.inr (h.right.side.only (Finset.mem_erase.mpr ⟨hn,he⟩) hu))

lemma inc : Inc E e = {e,f,g} := by
  ext I
  simp only [mem_inc,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨he,hd⟩
    obtain ⟨u,hu,hv⟩ := Finset.not_disjoint_iff.mp hd
    exact h.choices he hu hv
  rintro (rfl|rfl|rfl)
  · exact ⟨h.cut.edge,Finset.not_disjoint_iff.mpr ⟨_,h.root,h.root⟩⟩
  · exact ⟨h.left.member,Finset.not_disjoint_iff.mpr ⟨_,h.left.side.tip,h.root⟩⟩
  exact ⟨h.right.member,Finset.not_disjoint_iff.mpr ⟨_,h.right.side.tip,h.flip.root⟩⟩

lemma tail : del E e ⊆ stub E e x := by
  intro I hI
  obtain ⟨hI,hd⟩ := mem_del.mp hI
  exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
    ⟨by rintro rfl;exact Finset.disjoint_left.mp hd h.root h.root,hI⟩)

lemma clean : Clean (del E e) := h.fail.piece.clean.mono (del_subset ..)

lemma lift (hu : u ∈ verts E) (hn : u ∉ e) : u ∈ verts (stub E e x) := by
  rw [h.cut.room]
  exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hn h.cut.tip,hu⟩

end Braces
end Liu757

module

public import OPL.Liu757.Expand

@[expose] public section

/-!
# Lengthening a pair by a fresh leaf without changing its price
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


structure Shoot (B : Family α) (U f : Finset α) (x : α) : Prop where
  base : Piece B
  pair : U ∈ B
  size : U.card = 2
  eq : f = insert x U
  fresh : x ∉ verts B

namespace Shoot
variable (h : Shoot B U f x)
include h

lemma tip : x ∈ f := by rw [h.eq];simp
lemma free : x ∉ U := fun hn => h.fresh (subset_verts h.pair hn)
lemma under : U ⊆ f := by rw [h.eq]; exact Finset.subset_insert ..
lemma three : f.card = 3 := by rw [h.eq,Finset.card_insert_of_notMem h.free,h.size]
lemma apart : f ∉ B.erase U :=
  fun hh => h.fresh (subset_verts (Finset.mem_erase.mp hh).2 h.tip)
lemma endpt : Pendant (grow B U f) f x := by
  refine ⟨Finset.mem_insert_self ..,h.tip,?_⟩
  intro I hi hx
  exact (Finset.mem_insert.mp hi).resolve_right (fun hu =>
    h.fresh (subset_verts (Finset.mem_erase.mp hu).2 hx))

lemma roll : ∃ y, project (fuse x y) (grow B U f) = B := by
  obtain ⟨y,hy⟩ := h.base.clean _ h.pair
  refine ⟨y,?_⟩
  rw [h.endpt.pivot,fuse_add h.tip,grow,Finset.erase_insert h.apart,h.eq,
    Finset.erase_insert h.free,Finset.insert_eq_of_mem hy,Finset.insert_erase h.pair]

lemma clean : Clean (grow B U f) := by
  intro I hi
  rcases Finset.mem_insert.mp hi with rfl|hh
  · exact ⟨_,h.tip⟩
  exact h.base.clean _ (Finset.mem_erase.mp hh).2

lemma tau : τ (grow B U f) = τ B := by
  refine le_antisymm ((grow_up h.pair h.under).tau h.base.clean) ?_
  obtain ⟨y,hy⟩ := h.roll
  have ht := project_tau (fuse x y) h.clean
  rwa [hy] at ht

lemma piece : Piece (grow B U f) := (grow_up h.pair h.under).piece h.base h.tau.ge

lemma room : verts (grow B U f) = insert x (verts B) := by
  have hh : verts ({U} ∪ B.erase U) = verts B := by
    rw [Finset.singleton_union,Finset.insert_erase h.pair]
  have hq : U ∪ verts (B.erase U) = verts B := by
    rw [verts_union,show verts {U} = U by simp [verts]] at hh
    exact hh
  calc
    _ = f ∪ verts (B.erase U) := by simp [grow,verts]
    _ = insert x _ := by rw [h.eq,Finset.insert_union,hq]

lemma exact (ho : f ∈ O) (Q : Family α) (hs : ∀ I ∈ B.erase U, I ∈ O ↔ I ∈ Q) :
    pot O (grow B U f) = pot Q B := by
  have hb := bill_agree hs
  have hk := Finset.sum_erase_add B (fee Q) h.pair
  have hF : fee O f = 2 := by simp [fee,h.three,ho]
  rw [fee_pair Q h.size] at hk
  have ht : bill O (grow B U f) = 2 + bill Q (B.erase U) := by
    rw [grow,←Finset.singleton_union,bill_add _ (by simp [h.apart]),hb]
    simp [bill,hF]
  unfold pot potOn
  rw [h.room,Finset.card_insert_of_notMem h.fresh,h.tau,ht]
  unfold bill
  omega

end Shoot
end Liu757

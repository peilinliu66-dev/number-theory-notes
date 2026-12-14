module

public import OPL.Liu757.RelayCost

@[expose] public section

/-!
# Transferred blocks and the unfused leaf charge
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Relay
variable (h : Relay O E Q Z C x u v y z T e f g)
local notation "A₁" => anchor x u f
local notation "A₂" => anchor x v g
local notation "K₀" => carryOn E C f g
local notation "W₀" => carried E C x u v f g
local notation "J₀" => (oldLabel O K₀)
local notation "φ₀" => shiftArms x u v f g
include h

lemma one (hi : i ∈ verts C) : deg K₀ i ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro I hI W hW
  obtain ⟨hi₁,hv⟩ := Finset.mem_filter.mp hI
  obtain ⟨hi₂,hw⟩ := Finset.mem_filter.mp hW
  obtain ⟨a,ha⟩ := h.stem (h.remaining hi₁ hv hi).1
  exact (ha.only (keep hi₁) hv).trans (ha.only (keep hi₂) hw).symm

lemma travel (hi : Fits J₀ D I) : migrants W₀ ∅ C I := by
  obtain ⟨a,ha,rfl⟩ := hi.frame
  have hu : a.rows ⊆ K₀ := fun _ he =>
    (Finset.mem_inter.mp (Finset.mem_inter.mp (ha he)).2).2
  have hs : a.On O E := by
    intro I he
    exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (keep (hu he))).1,
      (Finset.mem_inter.mp (Finset.mem_inter.mp (ha he)).2).1⟩
  refine h.voyage.travel (Finset.disjoint_left.mpr ?_) hs.fits
  intro i hi hc
  have := ((a.high hi).trans (deg_subset hu i)).trans (h.one hc)
  omega

lemma outside_of_ne (hi : i ∈ verts C) (hn : i ≠ x) (ha : I ∈ W₀) (hb : i ∈ I) :
    I ∈ K₀ := by
  simp only [carried,Finset.mem_insert] at ha
  rcases ha with rfl|rfl|ha
  · exact False.elim (Finset.disjoint_left.mp h.fOff ((Finset.mem_insert.mp hb).resolve_left hn) hi)
  · exact False.elim (Finset.disjoint_left.mp h.gOff ((Finset.mem_insert.mp hb).resolve_left hn) hi)
  exact ha

lemma odd (hs : D ⊆ W₀) (hn : ¬ D ⊆ del E (verts C)) (hx : x ∉ verts D) :
    ∃ i ∈ T, ∃ I ∈ K₀, i ∈ verts C ∧ i ∈ endsC C ∧ Pendant D I i := by
  obtain ⟨I,hI,hnot⟩ := Finset.not_subset.mp hn
  have ht : ¬ Disjoint I (verts C) := by
    intro hd
    have hu := hs hI
    simp only [carried,Finset.mem_insert] at hu
    rcases hu with h1|h1|hu
    · exact hx (subset_verts hI (by rw [h1];exact Finset.mem_insert_self ..))
    · exact hx (subset_verts hI (by rw [h1];exact Finset.mem_insert_self ..))
    exact hnot (mem_del.mpr ⟨(Finset.mem_sdiff.mp (keep hu)).1,hd⟩)
  obtain ⟨i,hi,hc⟩ := Finset.not_disjoint_iff.mp ht
  have hi' : i ≠ x := fun hh => hx (hh ▸ subset_verts hI hi)
  have hu := h.outside_of_ne hc hi' (hs hI) hi
  obtain ⟨hr,ha,hb⟩ := h.remaining hu hi hc
  obtain ⟨j,hj⟩ := h.stem hr
  refine ⟨i,h.rem i hr hi' ha hb,I,hu,hc,hr,hI,hi,?_⟩
  intro W hw hv
  exact (hj.only (keep (h.outside_of_ne hc hi' (hs hw) hv)) hv).trans
    (hj.only (keep hu) hi).symm

lemma charged (hs : D ⊆ W₀) (hd : Piece D) : debit J₀ W₀ ∅ C D ≤ 12 :=
  hinge_debit (x:=x) hs (fun _ hi => Or.inr (h.travel hi.1)) (h.stable hs hd)

lemma unmerged (hs : D ⊆ W₀) (hd : Piece D) (hn : ¬ D ⊆ del E (verts C))
    (hx : x ∉ verts D) : debit J₀ W₀ ∅ C D ≤ 6 := by
  obtain ⟨i,_,I,_,_,_,hi⟩ := h.odd hs hn hx
  exact clean_debit hs (fun _ ht => h.travel ht.1) (h.stable hs hd) (hi.fails (h.low (hs hi.edge)))

end Relay
end Liu757

module

public import OPL.Liu757.RelayShift

@[expose] public section

/-!
# Which true points, labels and rows survive merging the even rim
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

lemma start : A₁ ∈ W₀ := Finset.mem_insert_self ..
lemma stop : A₂ ∈ W₀ := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
lemma low (hi : I ∈ W₀) : 2 ≤ I.card := by
  simp only [carried,Finset.mem_insert] at hi
  rcases hi with rfl|rfl|hi
  · rw [h.new1.1];decide
  · rw [h.new2.1];decide
  exact h.large (Finset.mem_sdiff.mp (keep hi)).1

lemma parent (hi : I ∈ K₀) : I ∈ del E {y} := by
  have hh := keep hi
  refine mem_del.mpr ⟨(Finset.mem_sdiff.mp hh).1,Finset.disjoint_singleton_right.mpr ?_⟩
  exact fun hn => (Finset.mem_sdiff.mp h.cenY).2 (h.rim hh hn h.yC).1

lemma ready : Admiss J₀ W₀ := by
  refine ⟨fun I hi => Finset.card_pos.mp ((by decide : 0 < 2).trans_le (h.low hi)),?_,?_⟩
  · intro I hi
    simp only [carried,Finset.mem_insert] at hi
    rcases hi with rfl|rfl|hi
    · exact h.new1.1.le
    · exact h.new2.1.le
    exact h.admiss.size _ (Finset.mem_sdiff.mp (keep hi)).1
  refine (h.guarded _ h.yC).ordinary.mono ?_
  intro I hi
  obtain ⟨ho,hk⟩ := Finset.mem_inter.mp (Finset.mem_inter.mp hi).2
  exact Finset.mem_inter.mpr ⟨h.parent hk,ho⟩

lemma left (hi : i ∈ verts W₀) : i ∈ verts E := by
  obtain ⟨I,hI,hi⟩ := mem_verts.mp hi
  have hx := subset_verts (Finset.mem_inter.mp h.ordX).1 h.atX.tip
  simp only [carried,Finset.mem_insert] at hI
  rcases hI with rfl|rfl|hI
  · exact (Finset.mem_insert.mp hi).elim (fun hh => hh.symm ▸ hx)
      (fun hh => subset_verts (Finset.mem_inter.mp h.ordU).1 (Finset.mem_of_mem_erase hh))
  · exact (Finset.mem_insert.mp hi).elim (fun hh => hh.symm ▸ hx)
      (fun hh => subset_verts (Finset.mem_inter.mp h.ordV).1 (Finset.mem_of_mem_erase hh))
  exact subset_verts (Finset.mem_sdiff.mp (keep hI)).1 hi

lemma remaining (hi : I ∈ K₀) (hv : i ∈ I) (ha : i ∈ verts C) :
    i ∈ endsC C ∧ i ≠ u ∧ i ≠ v := by
  obtain ⟨hh,hn⟩ := Finset.mem_sdiff.mp hi
  refine ⟨(h.rim hh hv ha).1,fun hu => hn ?_,fun hv' => hn ?_⟩
  · exact Finset.mem_insert.mpr (.inl (h.atU.only hh (hu ▸ hv)))
  exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (h.atV.only hh (hv' ▸ hv))))

lemma rim' (hi : I ∈ W₀) (hv : i ∈ I) (ha : i ∈ verts C) :
    i ∈ endsC C ∧ i ≠ u ∧ i ≠ v := by
  simp only [carried,Finset.mem_insert] at hi
  rcases hi with rfl|rfl|hi
  · have he := (Finset.mem_insert.mp hv).resolve_right (fun hh => Finset.disjoint_left.mp h.fOff hh ha)
    rw [he];exact ⟨h.rimX,h.xu,h.xv⟩
  · have he := (Finset.mem_insert.mp hv).resolve_right (fun hh => Finset.disjoint_left.mp h.gOff hh ha)
    rw [he];exact ⟨h.rimX,h.xu,h.xv⟩
  exact h.remaining hi hv ha

lemma fewer : (verts W₀).card + 4 ≤ (verts E).card := by
  let H : Finset α := {u,v,y,z}
  have hn (i) (hi : i ∈ H) : i ∈ verts C := by
    simp only [H,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with hi|hi|hi|hi <;> rw [hi]
    · exact h.uC
    · exact h.vC
    · exact h.yC
    exact h.zC
  have ht : H ⊆ verts E \ verts W₀ := by
    intro i hi
    refine Finset.mem_sdiff.mpr ⟨verts_mono h.base.inside (hn i hi),?_⟩
    intro hx
    obtain ⟨I,hI,hx⟩ := mem_verts.mp hx
    obtain ⟨hr,hu,hv⟩ := h.rim' hI hx (hn i hi)
    simp only [H,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with hi|hi|hi|hi
    · exact hu hi
    · exact hv hi
    · exact (Finset.mem_sdiff.mp h.cenY).2 (hi ▸ hr)
    exact (Finset.mem_sdiff.mp h.cenZ).2 (hi ▸ hr)
  have h1 : u ≠ y := fun hh => (Finset.mem_sdiff.mp h.cenY).2 (hh ▸ h.rimU)
  have h2 : u ≠ z := fun hh => (Finset.mem_sdiff.mp h.cenZ).2 (hh ▸ h.rimU)
  have h3 : v ≠ y := fun hh => (Finset.mem_sdiff.mp h.cenY).2 (hh ▸ h.rimV)
  have h4 : v ≠ z := fun hh => (Finset.mem_sdiff.mp h.cenZ).2 (hh ▸ h.rimV)
  have hc : H.card = 4 := by simp [H,h.uv,h.yz,h1,h2,h3,h4]
  have hu := Finset.card_le_card ht
  have hv := Finset.card_sdiff_add_card_eq_card (show verts W₀ ⊆ verts E from fun _ => h.left)
  omega

end Relay
end Liu757

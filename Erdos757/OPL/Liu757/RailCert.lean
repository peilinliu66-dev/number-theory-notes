module

public import OPL.Liu757.RailFlow

@[expose] public section

/-!
# Both W configurations in both directions
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


variable {β : Type*} [DecidableEq β] {R₀ T₀ : Family β} {s₀ : Finset β} {φ : β → α}


namespace Rail

def test (U V : Finset α) (F : Family α) :=
  U ⊆ verts F ∧ V ⊆ verts F ∧ V.card = 2 ∧ Disjoint U V ∧
  (verts F \ U).card = F.card + 1 ∧
  ∀ J ∈ F.powerset, J ≠ F →
    (J.Nonempty → J.card < (verts J \ U).card) ∧ J.card ≤ (verts J \ (U ∪ V)).card

instance : Decidable (test U V F) := by unfold test; infer_instance

lemma valid_test (h : test U V F) (hs : F ⊆ B) : Jumper B U V F := by
  obtain ⟨hu,hv,hc,hd,hb,hj⟩ := h
  exact ⟨hs,hu,hv,hc,hd,hb,fun J h => (hj J (Finset.mem_powerset.mpr h.1) h.ne).1,
    fun J h => (hj J (Finset.mem_powerset.mpr h.1) h.ne).2⟩

def tri : Family (Fin 6) := {{0,2,4},{0,3,5},{1,4,5}}
def quad : Family (Fin 7) := {{2,1,4},{0,4,5},{2,5,6},{0,6,3}}

set_option maxRecDepth 5000
lemma sample : test {0,1} {2,3} tri ∧ test {2,3} {0,1} tri ∧
    test {0,1} {2,3} quad ∧ test {2,3} {0,1} quad := by decide +kernel

lemma sdiff (hi : Function.Injective φ) (P Q : Finset β) :
    (P.image φ \ Q.image φ).card = (P \ Q).card := by
  have hvalid : P.image φ \ Q.image φ = (P \ Q).image φ := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr
        ⟨hi',fun hv => hn (Finset.mem_image_of_mem _ hv)⟩,rfl⟩
    intro hx
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hi',hn⟩ := Finset.mem_sdiff.mp hi'
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hi',?_⟩
    intro hv
    obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp hv
    exact hn (hi hj' ▸ hj)
  rw [hvalid,Finset.card_image_of_injective _ hi]

lemma expose {U V : Finset β} (h : test U V R₀) (hi : Function.Injective φ)
    (hs : printRows φ R₀ ⊆ B) :
    Jumper B (U.image φ) (V.image φ) (printRows φ R₀) := by
  obtain ⟨hu,hv,hc,hd,hb,hj⟩ := h
  apply valid_test _ hs
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [verts_print];exact Finset.image_subset_image hu
  · rw [verts_print];exact Finset.image_subset_image hv
  · rw [Finset.card_image_of_injective _ hi,hc]
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj',he⟩ := Finset.mem_image.mp hy
    exact Finset.disjoint_left.mp hd hi' (hi he ▸ hj')
  · rw [verts_print,sdiff hi,print_card hi,hb]
  intro J hJ hne
  obtain ⟨D,hs,rfl⟩ := print_pre (Finset.mem_powerset.mp hJ)
  have hc := hj _ (Finset.mem_powerset.mpr hs) (by rintro rfl;contradiction)
  rw [verts_print,←Finset.image_union,sdiff hi,sdiff hi,print_card hi]
  exact ⟨fun hh => hc.1 (Finset.card_pos.mp ((print_card hi D) ▸ Finset.card_pos.mpr hh)),hc.2⟩

end Rail
end Liu757

module

public import OPL.Liu757.Bloom

@[expose] public section

/-!
# Outside a deleted all-degree-two edge of a forbidden pattern every pair lies in one actual remaining row
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


set_option synthInstance.maxSize 12000
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def Canopy (R : Family α) : Prop := ∀ e ∈ R, (∀ i ∈ e, deg R i = 2) →
  ∀ i ∈ verts R, i ∉ e → ∀ j ∈ verts R, j ∉ e → ∃ g ∈ R, i ∈ g ∧ j ∈ g
instance : Decidable (Canopy A) := by unfold Canopy;infer_instance
lemma f7_canopy : Canopy f7 := by decide +kernel
lemma q8_canopy : Canopy q8 := by decide +kernel

lemma Avatar.canopy (h : Avatar A) : Canopy A := by
  have h1 : ∃ n, ∃ R : Family (Fin n), ∃ φ : Fin n → α, Function.Injective φ ∧
      A = printRows φ R ∧ Canopy R := by
    rcases h with ⟨φ,hi,he⟩|⟨φ,hi,he⟩
    · exact ⟨7,f7,φ,hi,he,f7_canopy⟩
    exact ⟨8,q8,φ,hi,he,q8_canopy⟩
  obtain ⟨n,R,φ,hi,rfl,hc⟩ := h1
  intro e he hd i hx ha j hy hb
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp he
  rw [verts_print] at hx hy
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
  have hh : ∀ i ∈ g, deg R i = 2 := by
    intro k hk
    rw [←print_deg hi]
    exact hd _ (Finset.mem_image_of_mem _ hk)
  obtain ⟨f,hf,hf',hf''⟩ := hc _ hg hh s hs (fun h => ha (Finset.mem_image_of_mem _ h))
    t ht (fun h => hb (Finset.mem_image_of_mem _ h))
  exact ⟨f.image φ,Finset.mem_image_of_mem _ hf,Finset.mem_image_of_mem _ hf',Finset.mem_image_of_mem _ hf''⟩
end Liu757

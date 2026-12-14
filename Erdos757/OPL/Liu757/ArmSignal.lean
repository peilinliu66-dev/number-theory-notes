module

public import OPL.Liu757.NoDouble

@[expose] public section

/-!
# Rim point certificates independent of the choice of merger
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


variable {β : Type*} [DecidableEq β] {R₀ T₀ : Family β} {s₀ : Finset β} {φ : β → α}


set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 6000

def RimJumps (R₀ : Family β) : Prop :=
  ∀ i ∈ verts R₀, deg R₀ i = 2 → ∀ e ∈ R₀, i ∈ e →
    ∀ f ∈ R₀, i ∈ f → e ≠ f →
      Rail.test (e.erase i) (f.erase i) (del R₀ {i})

instance : Decidable (RimJumps R₀) := by unfold RimJumps; infer_instance
lemma f7_jumps : RimJumps f7 := by decide +kernel
lemma q8_jumps : RimJumps q8 := by decide +kernel

lemma Avatar.rim (h : Avatar D) (hz : deg D z = 2)
    (hu : insert z U ∈ D) (hv : insert z V ∈ D) (ha : z ∉ U) (hb : z ∉ V)
    (hne : U ≠ V) (hs : del D {z} ⊆ B) :
    ∃ F, Jumper B U V F ∧ Jumper B V U F := by
  have hh : ∃ n, ∃ R : Family (Fin n), ∃ ψ : Fin n → α, Function.Injective ψ ∧
      D = printRows ψ R ∧ RimJumps R := by
    rcases h with ⟨ψ,hi,he⟩|⟨ψ,hi,he⟩
    · exact ⟨7,f7,ψ,hi,he,f7_jumps⟩
    exact ⟨8,q8,ψ,hi,he,q8_jumps⟩
  obtain ⟨n,R,ψ,hi,rfl,ht⟩ := hh
  have hloc := subset_verts hu (Finset.mem_insert_self ..)
  rw [verts_print] at hloc
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hloc
  rw [print_deg hi] at hz
  obtain ⟨C,hC,he⟩ := Finset.mem_image.mp hu
  obtain ⟨D,hD,hf⟩ := Finset.mem_image.mp hv
  have ha' : j ∈ C := by
    have h : ψ j ∈ C.image ψ := by rw [he];exact Finset.mem_insert_self ..
    simpa only [Finset.mem_image,hi.eq_iff,exists_eq_right] using h
  have hb' : j ∈ D := by
    have h : ψ j ∈ D.image ψ := by rw [hf];exact Finset.mem_insert_self ..
    simpa only [Finset.mem_image,hi.eq_iff,exists_eq_right] using h
  have hu' : (C.erase j).image ψ = U := by
    rw [Finset.image_erase hi,he,Finset.erase_insert ha]
  have hv' : (D.erase j).image ψ = V := by
    rw [Finset.image_erase hi,hf,Finset.erase_insert hb]
  have heq : C ≠ D := by rintro rfl;exact hne (hu'.symm.trans hv')
  have hs' : printRows ψ (del R {j}) ⊆ B := by
    intro g hg
    obtain ⟨e,hh,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hm,hd⟩ := mem_del.mp hh
    apply hs
    refine mem_del.mpr ⟨Finset.mem_image_of_mem _ hm,?_⟩
    simpa only [Finset.disjoint_singleton_right,Finset.mem_image,hi.eq_iff,exists_eq_right] using hd
  rw [← hu',← hv']
  exact ⟨_,Rail.expose (ht j hj hz C hC ha' D hD hb' heq) hi hs',
    Rail.expose (ht j hj hz D hD hb' C hC ha' (Ne.symm heq)) hi hs'⟩

end Liu757

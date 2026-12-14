module

public import OPL.Liu757.VoyagePrice

@[expose] public section

/-!
# Two transversal directions on the six-arm wheel
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


/-- A wheel with centres y,z; identify the alternating rim points x,u,v.
The remaining rim points constitute T. -/
structure Medal (O E Q : Family α) (Z : Finset α) (C : Family α)
    (x u v y z : α) (T : Finset α) : Prop extends Wheel O E Q Z C where
  six : C.card = 6
  rimX : x ∈ endsC C
  rimU : u ∈ endsC C
  rimV : v ∈ endsC C
  cenY : y ∈ verts C \ endsC C
  cenZ : z ∈ verts C \ endsC C
  xu : x ≠ u
  xv : x ≠ v
  uv : u ≠ v
  yz : y ≠ z
  cover : IsTransversal C {x,u,v}
  other : IsTransversal C {y,z}
  width : T.card = 3
  rem : ∀ i ∈ endsC C, i ≠ x → i ≠ u → i ≠ v → i ∈ T
  sep : ∀ e ∈ E \ C, ∀ i ∈ e, ∀ j ∈ e, i ∈ verts C → j ∈ verts C → i = j

lemma medal_facts : q8.card = 6 ∧ (6:Fin 8) ∈ verts q8 \ endsC q8 ∧
    (7:Fin 8) ∈ verts q8 \ endsC q8 ∧ IsTransversal q8 {0,2,4} ∧
    IsTransversal q8 {6,7} ∧
      ∀ j ∈ endsC q8, j ≠ 0 → j ≠ 2 → j ≠ 4 → j ∈ ({1,3,5} : Finset (Fin 8)) := by
  unfold IsTransversal
  decide +kernel

attribute [local irreducible] q8

lemma Gear.medal {ρ : Fin 8 → α} {d : Fin 6 → Finset α} (h : Gear O E Q Z ρ d) :
    Medal O E Q Z (printRows ρ q8) (ρ 0) (ρ 2) (ρ 4) (ρ 6) (ρ 7)
      (({1,3,5} : Finset (Fin 8)).image ρ) := by
  obtain ⟨hc,h6,h7,hh,hk,hs⟩ := medal_facts
  have hi := h.inj
  have hcen (j) (hv : j ∈ verts q8 \ endsC q8) :
      ρ j ∈ verts (printRows ρ q8) \ endsC (printRows ρ q8) := by
    rw [verts_print,ends_print hi]
    obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hv,
      fun hh => by obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hh;exact hn (hi he ▸ ha)⟩
  refine ⟨h.toWheel,by rw [print_card hi];exact hc,h.low 0,h.low 2,h.low 4,
    hcen 6 h6,hcen 7 h7,hi.ne (by decide),
    hi.ne (by decide),hi.ne (by decide),hi.ne (by decide),?_,?_,?_,?_,?_⟩
  · simpa only [Finset.image_insert,Finset.image_singleton] using
      print_hit ρ hh
  · simpa only [Finset.image_insert,Finset.image_singleton] using
      print_hit ρ hk
  · rw [Finset.card_image_of_injective _ hi];decide +kernel
  · rw [ends_print hi]
    intro i he h0 h2 h4
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image_of_mem _ (hs _ hj (fun hh => h0 (congrArg ρ hh))
      (fun hh => h2 (congrArg ρ hh)) (fun hh => h4 (congrArg ρ hh)))
  intro e he i hi' j hj hu hv
  have hr := (Wheel.rim h.toWheel he hi' hu).1
  rw [ends_print hi,←rim8_exact,Finset.image_image] at hr
  obtain ⟨k,_,heq⟩ := Finset.mem_image.mp hr
  change pin8 ρ k = i at heq
  subst i
  have hh := (h.pins k).only he hi'
  subst e
  exact (h.lone k hj hv).symm

end Liu757

module

public import OPL.Liu757.PlantedImage

@[expose] public section

/-!
# Point deletion in Q and at the six non-central vertices of F
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem f7cert : ∀ j ∈ (Finset.univ : Finset (Fin 7)), j ≠ 0 →
    2 ≤ deg f7 j ∧ AllCuts (del f7 {j}) ∧ verts f7 \ {j} ⊆ verts (del f7 {j}) := by
  decide +kernel

private theorem q8cert : ∀ j ∈ (Finset.univ : Finset (Fin 8)),
    2 ≤ deg q8 j ∧ AllCuts (del q8 {j}) ∧ verts q8 \ {j} ⊆ verts (del q8 {j}) := by
  decide +kernel

theorem f7_planted {φ : Fin 7 → α} (hi : Function.Injective φ)
    (hs : embeds f7 φ E) (j : Fin 7) (hn : j ≠ 0) :
    Planted E (φ j) (f7.image (Finset.image φ)) :=
  let ⟨ht,hj,hc⟩ := f7cert j (Finset.mem_univ _) hn
  Planted.mapRows hi hs ht (allCuts_joined hj) hc

theorem q8_planted {φ : Fin 8 → α} (hi : Function.Injective φ)
    (hs : embeds q8 φ E) (j : Fin 8) :
    Planted E (φ j) (q8.image (Finset.image φ)) :=
  let ⟨ht,hj,hc⟩ := q8cert j (Finset.mem_univ _)
  Planted.mapRows hi hs ht (allCuts_joined hj) hc

theorem f7_hub_exception : ¬AllCuts (del f7 {0}) := by decide +kernel

end Liu757

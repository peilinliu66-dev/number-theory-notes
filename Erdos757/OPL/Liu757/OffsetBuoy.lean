module

public import OPL.Liu757.CabinBoy

@[expose] public section

/-!
# Charging at most one block through each compulsory new row
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}



lemma apart_two (hf : f.card ≤ 3) (hd : Disjoint I T)
    (hi : 2 ≤ (f ∩ I).card) (ht : 2 ≤ (f ∩ T).card) : False := by
  have hs := Finset.card_le_card (show (f ∩ I) ∪ (f ∩ T) ⊆ f from
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  rw [Finset.card_union_of_disjoint (hd.mono Finset.inter_subset_right Finset.inter_subset_right)] at hs
  omega

lemma roll_buoy (hs : D ⊆ M) (hh : Layout Q D H)
    (hm : ∀ I ∈ H, 0 < credit D I ∧
      ((f ∈ D ∩ Q ∧ f.card = 3 ∧ 2 ≤ (f ∩ I).card) ∨ migrants M G C I)) :
    3 * score D H ≤ 2 * tally M G C D + (if f ∈ D ∩ Q then 6 else 0) := by
  by_cases ha : ∃ I ∈ H, ¬migrants M G C I
  · obtain ⟨I,hi,hn⟩ := ha
    obtain ⟨h0,h1,h2⟩ := (hm I hi).2.resolve_right hn
    have hr := roll_score (G:=G) (C:=C) hs _ (hh.mono (Finset.erase_subset I H))
      (fun J hj => by
        obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
        exact ⟨(hm _ hj).1,(hm _ hj).2.resolve_left (fun h =>
          apart_two h1.le (hh.disj hj hi hne) h.2.2 h2)⟩)
    rw [if_pos h0]
    have hu := (hh.fits _ hi).max_credit
    have hsum := Finset.add_sum_erase H (credit D) hi
    unfold score at *
    omega
  push Not at ha
  exact (roll_score (G:=G) (C:=C) hs H hh
    (fun I hi => ⟨(hm I hi).1,ha I hi⟩)).trans (Nat.le_add_right ..)

namespace Fleet
variable (p : Fleet α)
open Dock
attribute [local irreducible] f7

def Floats (Q M G D : Family α) (f : Finset α) : Prop :=
  ∀ a : Frame α, a.On Q D → p.d.top ∈ a.rows ∨ f ∈ a.rows ∨ migrants M G p.d.core a.int

lemma floats {n : Fin 7} (hn : n = 5 ∨ n = 6)
    (hQ : ∀ g ∈ p.d.sand, g ∈ Q ↔ g ∈ p.d.O)
    (he : e = p.left ∨ e = p.right) (hred : e ∉ Q)
    (hm : ∀ i, i ∉ verts p.d.core → deg (p.ramp n) i ≤ deg M i + deg G i)
    (hs : D ⊆ insert f p.mid) : p.Floats Q M G D f := by
  intro a ha
  by_cases ht : p.d.top ∈ a.rows
  · exact .inl ht
  by_cases hf : f ∈ a.rows
  · exact .inr (.inl hf)
  refine .inr (.inr (p.returning hn hQ he hred hm ?_))
  intro j hj
  obtain ⟨hd,ho⟩ := Finset.mem_inter.mp (ha hj)
  have hsub := (Finset.mem_insert.mp (hs hd)).resolve_left (fun h => hf (h ▸ hj))
  exact Finset.mem_inter.mpr ⟨(Finset.mem_insert.mp hsub).resolve_left (fun h => ht (h ▸ hj)),ho⟩

lemma roll_cargo (hs : D ⊆ M) (hd : p.Gate D) (hh : Layout Q D H)
    (hpos : ∀ I ∈ H, 0 < credit D I) (hf : p.Floats Q M G D f)
    (hm : ∀ I ∈ H, p.d.point ∈ I → p.d.top ∉ D) :
    3 * score D H ≤ 2 * tally M G p.d.core D + (if f ∈ D ∩ Q then 6 else 0) := by
  apply roll_buoy hs hh
  intro L hi
  refine ⟨hpos _ hi,?_⟩
  obtain ⟨a,ha,rfl⟩ := (hh.fits _ hi).frame
  rcases hf _ ha with h|h|h
  · exact (hm _ hi (p.mooringPoint hd ha h) (ha.sub h)).elim
  · exact .inl ⟨ha h,a.row_size h,a.weight h⟩
  exact .inr h

end Fleet
end Liu757


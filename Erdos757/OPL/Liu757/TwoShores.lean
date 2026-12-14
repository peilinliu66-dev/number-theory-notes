module

public import OPL.Liu757.Ballast

@[expose] public section

/-!
# A two-sided gluing criterion with one new hinge
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


lemma on_fresh (ha : InQ A) (hs : D ⊆ insert e A)
    (hl : IsL3 D) (hy : y ∈ e) (hn : y ∉ verts A) : InQ D := by
  by_cases he : e ∈ D
  · have hh : D.erase e ⊆ A := fun _ hg => (Finset.mem_insert.mp
      (hs (Finset.mem_erase.mp hg).2)).resolve_left (Finset.mem_erase.mp hg).1
    have hd := ha.mono hh
    have hl' : IsL3 (insert e (D.erase e)) := by rwa [Finset.insert_erase he]
    have hu := hd.new_leaf hl' hy (fun hh' => hn (verts_mono hh hh'))
    rwa [Finset.insert_erase he] at hu
  exact ha.mono (fun _ hg => (Finset.mem_insert.mp (hs hg)).resolve_left (fun heq => he (heq ▸ hg)))

lemma InQ.two_shores (ha : InQ A) (hb : InQ B) (hc : (verts A ∩ verts B).card ≤ 1)
    (hl : IsL3 (insert e (insert f (A ∪ B)))) (he : y ∈ e) (hf : y ∈ f) (hne : e ≠ f)
    (hn : y ∉ verts (A ∪ B)) (hx : x ∈ e) (hxy : x ≠ y) (hxa : x ∉ verts A)
    (hz : z ∈ f) (hzy : z ≠ y) (hzb : z ∉ verts B) :
    InQ (insert e (insert f (A ∪ B))) := by
  have hq := ha.at_point hb hc
  refine InQ.build hl ?_
  intro D hs hh
  by_cases ie : e ∈ D
  case neg =>
    have hd : D ⊆ insert f (A ∪ B) := fun i hi => (Finset.mem_insert.mp (hs hi)).resolve_left
      (fun hi' => ie (hi' ▸ hi))
    exact (on_fresh hq hd (hl.mono hs) hf hn).secure (Finset.Subset.refl D) hh
  by_cases if' : f ∈ D
  case neg =>
    have hd : D ⊆ insert e (A ∪ B) := by
      intro i hi
      rcases Finset.mem_insert.mp (hs hi) with hi'|hi'
      · exact Finset.mem_insert.mpr (.inl hi')
      exact Finset.mem_insert_of_mem ((Finset.mem_insert.mp hi').resolve_left (fun hi' => if' (hi' ▸ hi)))
    exact (on_fresh hq hd (hl.mono hs) he hn).secure (Finset.Subset.refl D) hh
  have hv := subset_verts ie he
  have hna : y ∉ verts A := fun hy => hn (verts_mono Finset.subset_union_left hy)
  have hnb : y ∉ verts B := fun hy => hn (verts_mono Finset.subset_union_right hy)
  have hu : D ⊆ insert e (insert f ((D ∩ A) ∪ (D ∩ B))) := by
    intro i hi
    have hi' := hs hi
    simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_inter] at hi' ⊢
    tauto
  have hd : D.card ≤ (D ∩ A).card + (D ∩ B).card + 2 := by
    have h1 := (Finset.card_le_card hu).trans (Finset.card_insert_le ..)
    have h2 := Finset.card_insert_le f ((D ∩ A) ∪ (D ∩ B))
    have h3 := Finset.card_union_le (D ∩ A) (D ∩ B)
    omega
  rcases (D ∩ A).eq_empty_or_nonempty with h1|h1 <;>
    rcases (D ∩ B).eq_empty_or_nonempty with h2|h2
  · rw [h1,h2,Finset.card_empty] at hd
    have ho := hl.linear e (hs ie) f (hs if') hne
    have hw := Finset.card_union_add_card_inter e f
    rw [hl.card3 e (hs ie),hl.card3 f (hs if')] at hw
    have hg := Finset.card_le_card (Finset.union_subset (subset_verts ie) (subset_verts if'))
    exact secure_three (by omega)
  · rw [h1,Finset.card_empty,Nat.zero_add] at hd
    exact beyond_two hb (subset_verts if' hz) hv hzy hzb hnb hd h2
  · rw [h2,Finset.card_empty,Nat.add_zero] at hd
    exact beyond_two ha (subset_verts ie hx) hv hxy hxa hna hd h1
  exact joined_two ha hb hc hv hna hnb hd h1 h2
end Liu757

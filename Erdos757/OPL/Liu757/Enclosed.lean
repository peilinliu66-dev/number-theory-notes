module

public import OPL.Liu757.SixPressure

@[expose] public section

/-!
# Incidence concentration of an unpayable set of three links
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


lemma quad_pos_row (hf : ∀ g ∈ F, g.card ≤ 3)
    (hp : 3 < (pos F I).card) (e : Finset α) :
    ∃ p ∈ pos F I, p.1 ≠ e := by
  by_contra! h
  by_cases he : e ∈ F
  · have hs : pos F I ⊆ pos {e} I := by
      intro p hp
      exact mem_pos.mpr ⟨Finset.mem_singleton.mpr (h p hp),(mem_pos.mp hp).2⟩
    have ht := Finset.card_le_card hs
    rw [pos_left {e},Finset.sum_singleton] at ht
    exact hp.not_ge (ht.trans ((Finset.card_le_card Finset.inter_subset_left).trans (hf _ he)))
  obtain ⟨p,hp⟩ := Finset.card_pos.mp ((by decide : 0 < 3).trans hp)
  exact he (h p hp ▸ (mem_pos.mp hp).1)

namespace Refusal

variable (hf : Refusal E P B F)
include hf

lemma aligned (ht : TightRules O B) (h2 : seats E B = 2)
    (hi : I ∈ layout O B) (hj : U ∈ layout O B)
    {p q : Port α} (hp : p ∈ pos F I) (hq : q ∈ pos F U) (hne : p.1 ≠ q.1) :
    I = U := by
  by_contra hn
  have hp' := (mem_pos.mp hp).1
  have hq' := (mem_pos.mp hq).1
  have hs : ({p.1,q.1} : Family α) ⊆ F :=
    Finset.insert_subset hp' (Finset.singleton_subset_iff.mpr hq')
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp (show (F \ {p.1,q.1}).card = 1 by
    have hh := Finset.card_sdiff_add_card_eq_card hs
    rw [Finset.card_pair hne,hf.full,h2] at hh
    omega)
  have hgF : g ∈ F := Finset.sdiff_subset (show g ∈ F \ {p.1,q.1} by simp [hg])
  obtain ⟨v,hv,hvB⟩ := Finset.not_disjoint_iff.mp (hf.touch _ hgF)
  obtain ⟨T,hT,hT'⟩ := ht.extra _ _ (chosen_scored hi) (chosen_scored hj)
    ((chosen O B).1.disj hi hj hn) _ (mem_pos.mp hp).2.1 _ (mem_pos.mp hq).2.1 _ hvB
  apply hf.fail
  refine ⟨T,hT,?_⟩
  intro k hk
  by_cases hk' : k ∈ ({p.1,q.1} : Family α)
  · rcases Finset.mem_insert.mp hk' with rfl|he
    · exact ⟨p.2,Finset.mem_inter.mpr ⟨(mem_pos.mp hp).2.2,hT' (by simp)⟩⟩
    rw [Finset.mem_singleton.mp he]
    exact ⟨q.2,Finset.mem_inter.mpr ⟨(mem_pos.mp hq).2.2,hT' (by simp)⟩⟩
  have hg' : k = g := Finset.mem_singleton.mp (by rw [←hg]; exact Finset.mem_sdiff.mpr ⟨hk,hk'⟩)
  rw [hg']
  exact ⟨v,Finset.mem_inter.mpr ⟨hv,hT' (by simp)⟩⟩

lemma concentrated (ht : TightRules O B) (h2 : seats E B = 2)
    (hs : ∀ g ∈ F, g.card ≤ 3) (hmore : 3 < (pos F (verts (layout O B))).card) :
    ∃ I ∈ layout O B, pos F (verts (layout O B)) ⊆ pos F I := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp ((by decide : 0 < 3).trans hmore)
  obtain ⟨r,hr,hrp⟩ := quad_pos_row hs hmore p.1
  obtain ⟨I,hi,hpi⟩ := mem_verts.mp (mem_pos.mp hp).2.1
  obtain ⟨J,hj,hrj⟩ := mem_verts.mp (mem_pos.mp hr).2.1
  have hp' := mem_pos.mpr ⟨(mem_pos.mp hp).1,hpi,(mem_pos.mp hp).2.2⟩
  have hr' := mem_pos.mpr ⟨(mem_pos.mp hr).1,hrj,(mem_pos.mp hr).2.2⟩
  have he := hf.aligned ht h2 hj hi hr' hp' hrp
  subst J
  refine ⟨I,hi,?_⟩
  intro q hq
  obtain ⟨U,hu,hqu⟩ := mem_verts.mp (mem_pos.mp hq).2.1
  have hq' := mem_pos.mpr ⟨(mem_pos.mp hq).1,hqu,(mem_pos.mp hq).2.2⟩
  by_cases hne : q.1 = p.1
  · rw [hf.aligned ht h2 hi hu hr' hq' (by rw [hne];exact hrp)]
    exact hq'
  rw [hf.aligned ht h2 hi hu hp' hq' (Ne.symm hne)]
  exact hq'

end Refusal

end Liu757

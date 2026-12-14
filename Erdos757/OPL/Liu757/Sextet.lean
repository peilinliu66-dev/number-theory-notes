module

public import OPL.Liu757.SpokeRail

@[expose] public section

/-!
# Four indicated terminals and the off-spoke arm relation
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


def Cable (B : Family α) (U V : Finset α) : Prop :=
  ∃ D z, Avatar D ∧ deg D z = 2 ∧ insert z U ∈ D ∧ insert z V ∈ D ∧ z ∉ U ∧ z ∉ V ∧
    U ≠ V ∧ del D {z} ⊆ B

lemma Cable.rev (h : Cable B U V) : Cable B V U := by
  obtain ⟨D,z,ha,hz,hu,hv,hx,hy,hn,hs⟩ := h
  exact ⟨D,z,ha,hz,hv,hu,hy,hx,Ne.symm hn,hs⟩

lemma Cable.both (h : Cable B U V) :
    ∃ F, Jumper B U V F ∧ Jumper B V U F := by
  obtain ⟨D,z,ha,hz,hu,hv,hx,hy,hn,hs⟩ := h
  exact ha.rim hz hu hv hx hy hn hs

def Wave (B : Family α) (U T : Finset α) : Prop :=
  railRank B (U ∪ T) ≤ 2 ∨ Cable B U T

def Crossed (B : Family α) (U V W T : Finset α) : Prop :=
  Wave B U T ∨ railRank B (U ∪ V ∪ W ∪ T) ≤ 3 ∨
  railRank B (V ∪ W ∪ U) ≤ 2 ∨ railRank B (V ∪ W ∪ T) ≤ 2 ∨ U ∪ T = V ∪ W

namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

structure Rig (d : Dock α) (U V W T : Finset α) : Prop where
  one : d.Leg 1 U
  two : d.Leg 2 V
  three : d.Leg 3 W
  four : d.Leg 4 T
  outer : Disjoint U T
  inner : Disjoint V W

namespace TideMark
variable (h : TideMark d D) (r' : d.Rig U V W T)
include h r'

lemma rack : D \ d.board ⊆ {d.top,insert (d.ρ 2) V,insert (d.ρ 3) W,
    insert d.point U,insert d.point T} := by
  intro e he
  obtain ⟨he,hb⟩ := Finset.mem_sdiff.mp he
  simp only [Finset.mem_insert,Finset.mem_singleton]
  by_cases hh : e = d.top
  · exact .inl hh
  obtain ⟨g,hg,rfl,hi⟩ := h.origin he hh hb
  have hm := (Finset.mem_inter.mp hg).1
  rcases hi with hi|hi|hi|hi
  · rw [r'.one.arm.only hm hi,r'.one.map];exact .inr (.inr (.inr (.inl rfl)))
  · rw [r'.two.arm.only hm hi,r'.two.map];exact .inr (.inl rfl)
  · rw [r'.three.arm.only hm hi,r'.three.map];exact .inr (.inr (.inl rfl))
  rw [r'.four.arm.only hm hi,r'.four.map];exact .inr (.inr (.inr (.inr rfl)))

lemma hook (he : e ∈ D) (hx : d.point ∈ e) :
    e = d.top ∨ e = insert d.point U ∨ e = insert d.point T := by
  have hn : e ∉ d.board := fun he' => Finset.disjoint_left.mp
    (d.sea_far (show d.board ⊆ d.sand from Finset.inter_subset_left))
      (subset_verts he' hx) (d.loc _)
  have hp := h.rack r' (Finset.mem_sdiff.mpr ⟨he,hn⟩)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|hp
  · exact .inl rfl
  · exact False.elim (d.nodup (show (1:Fin 7) ≠ 2 by decide)
      ((Finset.mem_insert.mp hx).resolve_right (r'.two.avoids _)))
  · exact False.elim (d.nodup (show (1:Fin 7) ≠ 3 by decide)
      ((Finset.mem_insert.mp hx).resolve_right (r'.three.avoids _)))
  exact .inr hp

lemma missing (ht : d.top ∉ D) :
    D \ d.board ⊆ {insert d.point U,insert d.point T} := by
  intro e he
  have hs := h.rack r' he
  have hh := (Finset.mem_sdiff.mp he).1
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs ⊢
  rcases hs with rfl|rfl|rfl|hs
  · contradiction
  · exact (ht (h.force_top (k:=2) (by decide) (by decide)
      (subset_verts hh (Finset.mem_insert_self ..)))).elim
  · exact (ht (h.force_top (k:=3) (by decide) (by decide)
      (subset_verts hh (Finset.mem_insert_self ..)))).elim
  exact hs

lemma submerged (ht : d.top ∉ D) : Wave d.board U T := by
  have hs := h.missing r' ht
  have ha := h.toHazard.shrink (Finset.Subset.refl D)
  have hh : ∀ e ∈ D, d.point ∈ e → e = insert d.point U ∨ e = insert d.point T :=
    fun _ he hx => (h.hook r' he hx).resolve_left (fun heq => ht (heq ▸ he))
  obtain ⟨e,he,hb⟩ := Finset.not_subset.mp (h.avoid d.board_fair)
  have hm : insert d.point U ∈ D ∧ insert d.point T ∈ D := by
    have h₀ := hs (Finset.mem_sdiff.mpr ⟨he,hb⟩)
    simp only [Finset.mem_insert,Finset.mem_singleton] at h₀
    rcases h₀ with rfl|rfl
    · exact ⟨he,ha.press he (Finset.mem_insert_self ..) hh⟩
    exact ⟨ha.press he (Finset.mem_insert_self ..) (fun _ hx hv => (hh _ hx hv).symm),he⟩
  obtain ⟨hu,hv⟩ := hm
  rcases h.bad with hp|hp
  · left
    have hu' := (Finset.subset_insert ..).trans (subset_verts hu)
    have hv' := (Finset.subset_insert ..).trans (subset_verts hv)
    have ht' := h.cap hp (Finset.union_subset hu' hv')
      (Finset.disjoint_union_left.mpr ⟨r'.one.off,r'.four.off⟩)
    have hm := Finset.card_pos.mpr (show (verts D ∩ verts d.core).Nonempty from
      ⟨_,Finset.mem_inter.mpr ⟨subset_verts hu (Finset.mem_insert_self ..),d.loc _⟩⟩)
    have hk : (D \ d.board).card ≤ 2 :=
      (Finset.card_le_card hs).trans ((Finset.card_insert_le ..).trans (by simp))
    omega
  right
  refine ⟨D,d.point,hp,ha.exact hu (Finset.mem_insert_self ..) hh,hu,hv,
    r'.one.avoids _,r'.four.avoids _,?_,?_⟩
  · intro heq
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < T.card from by rw [r'.four.two];decide)
    exact Finset.disjoint_left.mp r'.outer (heq.symm ▸ hj) hj
  intro g hg
  obtain ⟨hg,hn⟩ := mem_del.mp hg
  by_contra hno
  have hgg := hs (Finset.mem_sdiff.mpr ⟨hg,hno⟩)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hgg
  rcases hgg with rfl|rfl <;>
    exact Finset.disjoint_left.mp hn (Finset.mem_insert_self ..) (Finset.mem_singleton_self _)

end TideMark
end Dock
end Liu757

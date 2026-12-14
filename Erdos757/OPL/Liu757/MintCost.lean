module

public import OPL.Liu757.Mint

@[expose] public section

/-!
# The expansion is a critical piece
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {c : α}
namespace Mint
variable (h : Mint O E c u v x y z)
local notation "Δ" => (insert c (insert u (singleton v)) : Finset α)
local notation "Λ" => (insert x (insert c (singleton u)) : Finset α)
local notation "Ξ" => (insert y (insert c (singleton v)) : Finset α)
local notation "Θ" => (insert z (insert x (singleton y)) : Finset α)
local notation "Ω" => mint (E.erase Δ) c u v x y z
local notation "Γ" => mint O c u v x y z
include h

lemma joined : Joined Ω := by
  have hj : Joined ({Θ, Ξ, Λ} : Family α) :=
    joined_triangle (x:=y) (y:=c) (z:=x) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  refine h.base.joined.supplant (x:=c) hj (by simp) h.old ?_ h.admiss.clean ?_
  · intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with hm|hm|hm <;> subst a
    · exact mem_verts.mpr ⟨Λ,by simp,by simp⟩
    · exact mem_verts.mpr ⟨Λ,by simp,by simp⟩
    exact mem_verts.mpr ⟨Ξ,by simp,by simp⟩
  ext; simp [mint]

omit h in
lemma hit (hi : e ∈ E) (ht : IsTransversal E T) (ht' : e = ({c,u,v} : Finset α)) :
    c ∈ T ∨ u ∈ T ∨ v ∈ T := by
  subst e
  obtain ⟨a,ha⟩ := ht _ hi
  simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with ⟨rfl|rfl|rfl,ha⟩ <;> tauto

omit h in
lemma lift (ht : c ∈ T ∨ u ∈ T ∨ v ∈ T) :
    ∃ a, IsTransversal ({Θ,Ξ,Λ} : Family α) (insert a T) := by
  by_cases hm : c ∈ T ∨ v ∈ T
  · refine ⟨x,?_⟩
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact ⟨x,by simp⟩
    · rcases hm with hm|hm
      · exact ⟨c,by simp [hm]⟩
      exact ⟨v,by simp [hm]⟩
    exact ⟨x,by simp⟩
  have hu : u ∈ T := by tauto
  refine ⟨y,?_⟩
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl
  · exact ⟨y,by simp⟩
  · exact ⟨y,by simp⟩
  exact ⟨u,by simp [hu]⟩

lemma cost : τ Ω = τ E + 1 := by
  apply le_antisymm
  · obtain ⟨T,hT⟩ := h.base.clean.opt
    obtain ⟨a,ha⟩ := lift (x:=x) (y:=y) (z:=z) (hit h.old hT.1 rfl)
    rw [←hT.2]
    refine (tau_le (T:=insert a T) ?_).trans (Finset.card_insert_le ..)
    intro e he
    simp only [mint,Finset.mem_insert] at he
    rcases he with rfl|rfl|rfl|he
    · exact ha _ (by simp)
    · exact ha _ (by simp)
    · exact ha _ (by simp)
    exact enlarge hT.1 (Finset.subset_insert a T) _ (Finset.mem_erase.mp he).2
  obtain ⟨T,hT⟩ := h.admiss.clean.opt
  have hB : IsTransversal (E.erase Δ) (T ∩ verts E) := by
    intro e he
    obtain ⟨w,hw⟩ := hT.1 e (by simp only [mint,Finset.mem_insert];exact .inr (.inr (.inr he)))
    obtain ⟨he',ht⟩ := Finset.mem_inter.mp hw
    exact ⟨w,Finset.mem_inter.mpr ⟨he',Finset.mem_inter.mpr ⟨ht,
      subset_verts (Finset.mem_erase.mp he).2 he'⟩⟩⟩
  have hc := Finset.card_sdiff_add_card_inter T (verts E)
  rw [hT.2] at hc
  by_cases hm : (Δ ∩ T).Nonempty
  · have he : IsTransversal E (T ∩ verts E) := by
      intro e he
      by_cases h0 : e = Δ
      · subst e
        obtain ⟨j,hj⟩ := hm
        obtain ⟨hd,ht⟩ := Finset.mem_inter.mp hj
        exact ⟨j,Finset.mem_inter.mpr ⟨hd,Finset.mem_inter.mpr ⟨ht,h.here hd⟩⟩⟩
      exact hB _ (Finset.mem_erase.mpr ⟨h0,he⟩)
    have ht := tau_le he
    obtain ⟨j,hj⟩ := hT.1 Θ (by simp [mint])
    have hpos : 0 < (T \ verts E).card := by
      refine Finset.card_pos.mpr ⟨j,Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hj).2,?_⟩⟩
      have hv := (Finset.mem_inter.mp hj).1
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · exact h.dz
      · exact h.dx
      exact h.dy
    omega
  have hf : ∀ j ∈ Δ, j ∉ T := fun _ hj hT' => hm ⟨_,Finset.mem_inter.mpr ⟨hj,hT'⟩⟩
  have hx := (hit (c:=x) (u:=c) (v:=u) (e:=Λ) (E:=Ω) (by simp [mint]) hT.1 rfl).resolve_right
    (not_or.mpr ⟨hf _ (by simp),hf _ (by simp)⟩)
  have hy := (hit (c:=y) (u:=c) (v:=v) (e:=Ξ) (E:=Ω) (by simp [mint]) hT.1 rfl).resolve_right
    (not_or.mpr ⟨hf _ (by simp),hf _ (by simp)⟩)
  have hpos := Finset.card_le_card (show ({x,y}:Finset α) ⊆ T \ verts E from
    Finset.insert_subset (Finset.mem_sdiff.mpr ⟨hx,h.dx⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hy,h.dy⟩)))
  simp [h.xy] at hpos
  have := h.base.crit.save h.base.clean h.old
  have := tau_le hB
  omega

end Mint
end Liu757

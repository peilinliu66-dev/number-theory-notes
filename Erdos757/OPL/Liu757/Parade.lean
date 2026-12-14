module

public import OPL.Liu757.RudderAtom

@[expose] public section

/-!
# Shared induction data for the three reductions at the six separated arms
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace Fleet
variable (p : Fleet α)
open Dock
attribute [local irreducible] f7


structure Parade (Q M G : Family α) (e f : Finset α) : Prop where
  short : measure M + 5 < measure p.d.E
  adm : Admiss Q M
  big : ∀ {g}, g ∈ M → 2 ≤ g.card
  mark : e = p.left ∨ e = p.right
  red : e ∉ Q
  gate : p.Gate M
  lin : IsL3 (M ∩ insert e Q)
  core : ∀ i ∈ verts M, i ∈ verts p.d.core → i ∈ p.d.top
  travel : p.Floats Q M G M f
  arms : ∀ i ∈ p.U ∪ p.V, 3 ≤ deg M i + deg G i
  pair : f ∈ M → f ∉ Q → ∀ D ⊆ M, f ∈ D → Piece D → excess Q D ≤ 2

namespace Parade
variable {p : Fleet α} (h : p.Parade Q M G e f)
include h

lemma room (hs : D ⊆ M) : measure D + 5 < measure p.d.E := by
  have := h.short
  have := Finset.card_le_card hs
  have := Finset.card_le_card (verts_mono hs)
  unfold measure at *
  omega

lemma smaller (hs : D ⊆ M) : measure D < measure p.d.E := by have := h.room hs;omega

lemma good (hs : D ⊆ M) (hp : Piece D) : Good Q D :=
  p.d.src.ih _ _ (h.smaller hs) (h.adm.mono hs) hp

lemma ch (hs : D ⊆ M) (hp : Piece D) : Challenge Q D :=
  ⟨h.adm.mono hs,hp,fun {_} hg => h.big (hs hg),fun _ _ hm => p.d.src.ih _ _ (hm.trans (h.smaller hs))⟩

lemma free (hs : D ⊆ M) : p.Gate D := p.gate_mono h.gate hs
lemma wax (hs : D ⊆ M) : IsL3 (D ∩ insert e Q) :=
  h.lin.mono (Finset.inter_subset_inter hs (Finset.Subset.refl _))

lemma floats (hs : D ⊆ M) : p.Floats Q M G D f :=
  fun _ ha => h.travel _ (Finset.Subset.trans ha (Finset.inter_subset_inter hs (Finset.Subset.refl _)))

lemma atom (hs : D ⊆ M) (hd : Piece D) (he : e ∈ D) (hp : pot Q D = 2) (hz : L Q D = 0) :
    (verts D).card = 7 ∧ D.card = 5 := by
  have out {k : Fin 7} (hk : p.d.ρ k ∉ p.d.top) : p.d.ρ k ∉ verts D :=
    fun hi => hk (h.core _ (verts_mono hs hi) (p.d.loc k))
  exact small_mint p.d.src.toChallenge (h.adm.mono hs) hd (h.room hs) he h.red (h.wax hs)
    (out (k:=0) (by simp [top])) (out (k:=5) (by simp [top])) (out (k:=6) (by simp [top]))
    (p.d.nodup (by decide)) (p.d.nodup (by decide)) (p.d.nodup (by decide)) hp hz

lemma vacant (hs : D ⊆ M) (hd : Piece D) (ht : p.d.top ∉ D) (hv : ¬ Disjoint (verts D) p.d.top)
    (hp : pot Q D = 2) (hz : L Q D = 0) (hc : PairCompatible D) :
    debit Q M G p.d.core D ≤ 6 := by
  obtain ⟨i,hi,hi'⟩ := Finset.not_disjoint_iff.mp hv
  have hhi := hc.not_tip hi (h.ch hs hd).large
  have hneq {g : Finset α} (hg : g ∈ D) : g ≠ p.d.top := fun he => ht (he ▸ hg)
  have hl {g : Finset α} (hg : g ∈ D.filter (i ∈ ·)) :
      g = p.left ∨ g = p.right := by
    obtain ⟨hg,hgi⟩ := Finset.mem_filter.mp hg
    have hn : i = p.d.point := by
      simp only [top,Finset.mem_insert,Finset.mem_singleton] at hi'
      rcases hi' with rfl|rfl|rfl
      · rfl
      · have ht' : deg D (p.d.ρ 2) ≤ 1 := Finset.card_le_one.mpr (fun f hf g hg =>
          have h₁ := Finset.mem_filter.mp hf
          have h₂ := Finset.mem_filter.mp hg
          (((p.lateral (h.free hs) h₁.1).1 h₁.2).resolve_left (hneq h₁.1)).trans
            (((p.lateral (h.free hs) h₂.1).1 h₂.2).resolve_left (hneq h₂.1)).symm)
        omega
      have ht' : deg D (p.d.ρ 3) ≤ 1 := Finset.card_le_one.mpr (fun f hf g hg =>
        have h₁ := Finset.mem_filter.mp hf
        have h₂ := Finset.mem_filter.mp hg
        (((p.lateral (h.free hs) h₁.1).2 h₁.2).resolve_left (hneq h₁.1)).trans
          (((p.lateral (h.free hs) h₂.1).2 h₂.2).resolve_left (hneq h₂.1)).symm)
      omega
    have hx := p.upper (h.free hs) (mem_fan.mpr ⟨hg,hn ▸ hgi⟩)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    exact hx.resolve_left (hneq hg)
  have heq : D.filter (i ∈ ·) = {p.left,p.right} := Finset.eq_of_subset_of_card_le
    (fun _ h => Finset.mem_insert.mpr ((hl h).imp_right (fun h => Finset.mem_singleton.mpr h)))
    ((Finset.card_insert_le ..).trans (by rw [Finset.card_singleton];exact hhi))
  have hh : ({p.left,p.right}:Family α) ⊆ D := heq ▸ Finset.filter_subset _ _
  have he : e ∈ D := hh (by simpa only [Finset.mem_insert,Finset.mem_singleton] using h.mark)
  have hl' : p.left ∈ D := hh (by simp)
  have hr' : p.right ∈ D := hh (by simp)
  obtain ⟨hn,hm⟩ := h.atom hs hd he hp hz
  exact small_debit hs (h.adm.mono hs) hc (h.ch hs hd).large hp hn hm
    (Finset.union_subset ((Finset.subset_insert ..).trans (subset_verts hl'))
      ((Finset.subset_insert ..).trans (subset_verts hr')))
    (by rw [Finset.card_union_of_disjoint p.ring.d0,p.ring.t0,p.ring.t1])
    (Finset.disjoint_union_left.mpr ⟨p.legs.a0.off,p.legs.a1.off⟩) h.arms
end Parade

end Fleet
end Liu757


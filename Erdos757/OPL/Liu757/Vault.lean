module

public import OPL.Liu757.StrongRim

@[expose] public section

/-!
# The two replacement rows: an abstract component account (§§11 and 12)
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B M Q K H J : Family α} {P S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m : ℕ}



variable {u v i l : α}


/-- A V-row and a leaf-row plus all old rows. c=0 for the ordinary
comparison, c=1 for the compressed pair comparison. -/
structure Vault (α : Type*) where
  O : Family α
  E : Family α
  Q : Family α
  M : Family α
  C : Family α
  G : Family α
  σ : Finset α → Finset α
  Δ : Family α
  V : Finset α
  L : Finset α
  x : α
  l : α
  c : ℕ

namespace Vault
variable (d : Vault α)
abbrev old := d.M \ {d.V,d.L}
abbrev N (P : Collection α) := native d.E (verts d.C) P
abbrev R (P : Collection α) := foreign d.E (verts d.C) P
def lost (e : Finset α) (P : Collection α) : ℕ := if e ∈ total P then 0 else 1
abbrev a (P : Collection α) := lost d.V P
abbrev b (P : Collection α) := lost d.L P
abbrev j (P : Collection α) := (d.old \ total P).card
abbrev r (P : Collection α) := (verts d.M \ verts (total P)).card
noncomputable abbrev wage (D : Family α) := debit d.Q d.M d.G d.C D

structure Sound : Prop where
  move : Voyage d.O d.E d.Q d.M d.C d.G {d.V,d.L} d.σ d.Δ
  admiss : Admiss d.Q d.M
  high : 2 ≤ pot d.Q d.M
  lin : d.c ≤ 1
  count : d.Δ.card ≤ d.c
  ghost : ∀ U, (pos d.G U).card ≤ d.c
  pts : verts {d.V,d.L} ⊆ verts d.C
  distinct : d.V ≠ d.L
  head : d.V ∈ d.M
  tail : Pendant d.M d.L d.l
  main : d.x ∈ d.V
  s1 : d.V.card = 3
  s2 : d.L.card = 3
  ih : ∀ D ⊆ d.M, Piece D → Good d.Q D
  prior : ∀ D ⊆ del d.E (verts d.C), Piece D → Good d.O D
  visible : ∀ I ∈ d.M, I ∉ del d.E (verts d.C) → ¬Disjoint I (d.V ∪ d.L)
  rate : ∀ D ⊆ d.M, Piece D → ¬ D ⊆ del d.E (verts d.C) →
      debit d.Q d.M d.G d.C D ≤ 6 + (6 - 6 * (d.c : ℤ))
  basic : ∀ D ⊆ d.M, Piece D → ¬ D ⊆ del d.E (verts d.C) → d.x ∉ verts D →
      debit d.Q d.M d.G d.C D ≤ 6

variable {d : Vault α}
lemma lost_le (e : Finset α) (P : Collection α) : lost e P ≤ 1 := by
  unfold lost;split <;> omega

lemma lost_eq : lost e P = 0 ↔ e ∈ total P := by simp [lost]
lemma lost_one : lost e P = 1 ↔ e ∉ total P := by simp [lost]

namespace Sound
variable (h : d.Sound) (hp : Reduces d.M P)
include h

lemma refund (P : Collection α) :
    (d.M \ total P).card = d.j P + d.a P + d.b P := by
  have hL : d.M = insert d.L (insert d.V d.old) := by
    ext e
    simp only [old,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    by_cases h1 : e = d.V
    · subst e;simp [h.head]
    by_cases h2 : e = d.L
    · subst e;simp [h.tail.edge]
    tauto
  have piece (A : Family α) (e : Finset α) (he : e ∉ A) :
      (insert e A \ total P).card = (A \ total P).card + lost e P := by
    by_cases hh : e ∈ total P
    · have hh' : insert e A \ total P = A \ total P := by
        ext i
        by_cases hi : i = e
        · subst i;simp [hh]
        simp [hi]
      rw [hh',lost_eq.mpr hh,Nat.add_zero]
    have hh' : insert e A \ total P = insert e (A \ total P) := by
      ext i
      by_cases hi : i = e
      · subst i;simp [hh]
      simp [hi]
    rw [hh',lost_one.mpr hh,Finset.card_insert_of_notMem (by simp [he])]
  change (d.M \ total P).card = (d.old \ total P).card + lost d.V P + lost d.L P
  conv => lhs;rw [hL]
  rw [piece _ d.L (by simp [old,h.distinct.symm]),piece _ d.V (by simp [old])]

include hp
lemma isolates : d.b P ≤ d.r P := by
  by_cases ht : d.L ∈ total P
  · rw [b,lost_eq.mpr ht];exact Nat.zero_le _
  rw [b,lost_one.mpr ht]
  apply Finset.card_pos.mpr
  refine ⟨d.l,Finset.mem_sdiff.mpr ⟨subset_verts h.tail.edge h.tail.tip,?_⟩⟩
  intro hv
  obtain ⟨e,he,hm⟩ := mem_verts.mp hv
  exact ht (h.tail.only (hp.sub he) hm ▸ he)

lemma rewards : (∑ D ∈ d.R P, d.wage D) ≤ 6 * ((d.R P).card : ℤ) + (6 - 6 * (d.c : ℤ)) := by
  have hh := h.lin
  exact hp.toPacking.one_extra (foreign_filter ..) d.x d.wage _ (by omega)
    (fun D hd => h.rate D ((sub_total (mem_foreign.mp hd).1).trans hp.sub)
      (hp.piece _ (mem_foreign.mp hd).1) (mem_foreign.mp hd).2)
    (fun D hd => h.basic D ((sub_total (mem_foreign.mp hd).1).trans hp.sub)
      (hp.piece _ (mem_foreign.mp hd).1) (mem_foreign.mp hd).2)
end Sound
end Vault
end Liu757

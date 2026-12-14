module

public import OPL.Liu757.NipAvoid

@[expose] public section

/-!
# Ordinary path propagation from any marked core point across the actual surviving rows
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


variable {C : Family α} {n : Fin 7}


def hot (P : Collection α) (i : α) : Prop := ∃ D ∈ P, i ∈ verts D ∧ ¬Disjoint (verts D) p.d.top

lemma burn (hp : Packing P) (he : e ∈ total P) (hi : i ∈ e) (hn : p.hot P i) :
    ∀ x ∈ e, p.hot P x := by
  obtain ⟨D,hd,hx,hz⟩ := hn
  obtain ⟨F,hf,he⟩ := mem_total.mp he
  have heq : D = F := by
    by_contra hh
    exact Finset.disjoint_left.mp (hp.disj hd hf hh) hx (subset_verts he hi)
  subst F
  exact fun _ h => ⟨D,hd,subset_verts he h,hz⟩

lemma heated (he : e ∈ total P) (ht : ¬Disjoint e p.d.top) : ∀ i ∈ e, p.hot P i := by
  obtain ⟨D,hd,he⟩ := mem_total.mp he
  exact fun _ h => ⟨D,hd,subset_verts he h,fun hh => ht (hh.mono_left (subset_verts he))⟩

lemma nativeCold (hp : Packing P) (hi : i ∈ verts (total (native E (verts p.d.core) P))) :
    ¬p.hot P i := by
  intro hx
  obtain ⟨e,he,hie⟩ := mem_verts.mp hi
  obtain ⟨D,hd,he⟩ := mem_total.mp he
  obtain ⟨F,hf,hx,hf'⟩ := hx
  have heq : D = F := by
    by_contra hh
    exact Finset.disjoint_left.mp (hp.disj (native_filter E (verts p.d.core) P hd) hf hh) (subset_verts he hie) hx
  subst F
  apply hf'
  apply Finset.disjoint_left.mpr
  intro j hj ht
  have hl : j ∈ verts (total (native E (verts p.d.core) P)) :=
    verts_mono (show D ⊆ total (native E (verts p.d.core) P) from fun _ h => mem_total.mpr ⟨D,hd,h⟩) hj
  exact Finset.disjoint_left.mp (native_disj ..) hl (p.keel ht)

lemma farCold (hp : Packing P) (hf : 0 < (p.far P f).card) (hi : i ∈ f) :
    ¬p.hot P i := by
  obtain ⟨D,hd⟩ := Finset.card_pos.mp hf
  obtain ⟨hd,hf,hz⟩ := Finset.mem_filter.mp hd
  rintro ⟨F,hj,hx,hk⟩
  have heq : D = F := by
    by_contra hh
    exact Finset.disjoint_left.mp (hp.disj hd hj hh) (subset_verts hf hi) hx
  exact hk (heq ▸ hz)

lemma crossOver (hp : Packing P) (he : e ∈ total P)
    (ht : Tether U V e) (hhot : ∀ i ∈ V, p.hot P i) :
    ∃ i ∈ U, p.hot P i := by
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp ht.1
  obtain ⟨y,hy,hy'⟩ := Finset.not_disjoint_iff.mp ht.2
  exact ⟨x,hx',p.burn hp he hy (hhot _ hy') x hx⟩

lemma runwayHot (hp : Packing P) (h : Runway B U V F)
    (hs : ∀ g ∈ F, g ≠ e → g ∈ total P) (hv : ∀ i ∈ V, p.hot P i)
    (hx : x ∈ U) (he : x ∉ e) : p.hot P x := by
  obtain ⟨g,hg,hn,hx,h',hh,hm,hab,hr⟩ := h.route x hx e he
  obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp hab
  obtain ⟨j,hj',hk⟩ := Finset.not_disjoint_iff.mp hr
  exact p.burn hp (hs _ hg hn) hi (p.burn hp (hs _ hh hm) hj' (hv _ hk) i hj) x hx

end Fleet
end Liu757


module

public import OPL.Liu757.Breakwater

@[expose] public section

/-!
# Two matching arms force an impossible one-row saving
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

abbrev Coarm (d : Dock α) (a b : Fin 7) : Prop :=
  ∀ g ∈ d.land, d.ρ a ∈ g → d.ρ b ∈ g

lemma partners {a b : Fin 7} (ha : a ≠ 0) (he : e ∈ d.land)
    (hx : d.ρ a ∈ e) (hy : d.ρ b ∈ e) : d.Coarm a b := by
  obtain ⟨g,hg⟩ := d.root ha
  intro k hk hi
  rwa [(hg.only hk hi).trans (hg.only he hx).symm]

lemma reverse {a b : Fin 7} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : d.Coarm a b) : d.Coarm b a := by
  obtain ⟨e,he⟩ := d.root ha
  exact partners hb he.edge (hc _ he.edge he.tip) he.tip

abbrev MateRule (π : Fin 7 → Fin 7) (x z : Fin 7) (V : Family (Fin 7)) :=
  ∀ S ∈ (Finset.univ : Finset (Fin 7)).powerset, IsTransversal f7 S → x ∈ S → z ∉ S →
    ∃ U ∈ V, IsTransversal f7 U ∧ U.card ≤ S.card ∧
      ∀ i : Fin 7, i ≠ 0 → i = z ∨ i ∈ S → i ∈ U ∨ π i ∈ U

lemma reject (hw : d.secure) {π : Fin 7 → Fin 7} {x z : Fin 7} {V : Family (Fin 7)}
    (hr : MateRule π x z V) (hp : ∀ i, d.Coarm i (π i)) (hx : x ≠ 0) (hz : z ≠ 0)
    (hn : ¬d.Coarm z x) : False := by
  obtain ⟨e,he⟩ := d.root hz
  obtain ⟨T,ht,hs,hc,hl⟩ := Wheel.saving hw (d.low hx) (Finset.mem_sdiff.mp he.edge).1
    (fun hi => hn (partners hz he.edge he.tip hi))
  obtain ⟨S,hS,hq⟩ := name_pre
    (show T ∩ verts d.core ⊆ Finset.univ.image d.ρ by rw [← d.names];exact Finset.inter_subset_right)
  have read (i : Fin 7) : d.ρ i ∈ T ↔ i ∈ S := by
    have hmx : d.ρ i ∈ T ↔ d.ρ i ∈ T ∩ verts d.core := by simp [d.loc]
    rw [hmx,hq];simp
  have hv : IsTransversal f7 S := by
    intro k hk
    have hkm : k.image d.ρ ∈ d.core := Finset.mem_image_of_mem _ hk
    have hkm' : k.image d.ρ ≠ e := fun h' => (Finset.mem_sdiff.mp he.edge).2 (h' ▸ hkm)
    obtain ⟨u,hu⟩ := ht.1 _ (Finset.mem_erase.mpr ⟨hkm',d.inside hkm⟩)
    obtain ⟨hu,hu'⟩ := Finset.mem_inter.mp hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨i,Finset.mem_inter.mpr ⟨hi,(read _).mp hu'⟩⟩
  obtain ⟨U,_,hcov,hnum,hd⟩ := hr S (Finset.mem_powerset.mpr hS) hv ((read _).mp hl)
    (fun hz' => Finset.disjoint_left.mp hc ((read _).mpr hz') he.tip)
  have hm : IsTransversal d.E ((T \ verts d.core) ∪ U.image d.ρ) := by
    intro g hg
    by_cases hh : g ∈ d.core
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hh
      obtain ⟨i,hi⟩ := hcov _ hk
      obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hi
      exact ⟨d.ρ i, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ h1,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ h2)⟩⟩
    have hgl := Finset.mem_sdiff.mpr ⟨hg,hh⟩
    suffices (g ∩ (T \ verts d.core)).Nonempty ∨
        ∃ i, d.ρ i ∈ g ∧ (i = z ∨ i ∈ S) by
      rcases this with ⟨i,hi⟩|⟨i,hi,hu⟩
      · exact ⟨i,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1,
          Finset.mem_union_left _ (Finset.mem_inter.mp hi).2⟩⟩
      have hi0 : i ≠ 0 := by rintro rfl;exact d.no_hub hgl hi
      rcases hd i hi0 hu with hi'|hi'
      · exact ⟨d.ρ i,Finset.mem_inter.mpr ⟨hi,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi')⟩⟩
      exact ⟨_, Finset.mem_inter.mpr ⟨hp _ g hgl hi,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi')⟩⟩
    by_cases hh : g = e
    · exact .inr ⟨z,hh.symm ▸ he.tip,.inl rfl⟩
    obtain ⟨v,hv⟩ := ht.1 _ (Finset.mem_erase.mpr ⟨hh,hg⟩)
    obtain ⟨hv,hv'⟩ := Finset.mem_inter.mp hv
    by_cases hm : v ∈ verts d.core
    · rw [d.names] at hm
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
      exact .inr ⟨i,hv,.inr ((read i).mp hv')⟩
    exact .inl ⟨_,Finset.mem_inter.mpr ⟨hv,Finset.mem_sdiff.mpr ⟨hv',hm⟩⟩⟩
  have hb := (tau_le hm).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ d.inj] at hb
  have hi := Finset.card_sdiff_add_card_inter T (verts d.core)
  rw [hq,Finset.card_image_of_injective _ d.inj] at hi
  omega
end Dock
end Liu757

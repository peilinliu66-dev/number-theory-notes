module

public import OPL.Liu757.NoBloom

@[expose] public section

/-!
# The new ordinary triple itself pays for every exterior occurrence of the opposite arm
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


structure Refit (f : Finset α) : Prop extends p.Berth f where
  usable : InQ (insert f p.d.board)

namespace Refit
variable {p : Fleet α} (h : p.Refit f)
local notation "B₁" => insert f p.d.sand
local notation "C₁" => insert f p.d.board
local notation "M₁" => p.across B₁
include h


lemma pilot : ∃ n : Fin 7, (n = 5 ∨ n = 6) ∧ p.stern n ⊆ f := by
  by_cases hx : p.Z ⊆ f
  · exact ⟨5,.inl rfl,by simpa [stern] using hx⟩
  obtain ⟨z,hz,hn⟩ := Finset.not_subset.mp hx
  have h₀ : p.tips = insert z f := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset (Finset.mem_union_right _ hz) h.sub)
    (by rw [Finset.card_insert_of_notMem hn,h.size]; exact p.top3.le)).symm
  refine ⟨6,.inr rfl,?_⟩
  have hw : p.W ⊆ p.tips := Finset.subset_union_left
  rw [h₀] at hw
  have hs : p.W ⊆ f := fun i hi => (Finset.mem_insert.mp (hw hi)).resolve_left
    (fun e => Finset.disjoint_left.mp p.free hi (e.symm ▸ hz))
  simpa [stern] using hs

lemma all : M₁ = insert f p.mid := by rw [across,p.unroll,Finset.union_insert]

lemma oldLabels (g : Finset α) (hg : g ∈ p.d.sand) : g ∈ C₁ ↔ g ∈ p.d.O := by
  have he : g ≠ f := fun hn => h.clear (hn ▸ hg)
  simp [board,hg,he]

lemma cost : bill C₁ B₁ = bill p.d.O p.d.sand + 2 := by
  have ha : bill C₁ p.d.sand = bill p.d.O p.d.sand := bill_agree h.oldLabels
  have hb : fee C₁ f = 2 := by simp [fee,h.size]
  rw [bill,Finset.sum_insert h.clear,hb,←ha]
  exact Nat.add_comm ..

lemma gain : p.Gain B₁ C₁ f := by
  have hh : verts B₁ ⊆ verts p.d.sand := by
    intro i hi
    obtain ⟨g,hg,hx⟩ := mem_verts.mp hi
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact p.tips_sand (h.sub hx)
    exact subset_verts hg hx
  have ht : C₁ ⊆ B₁ := Finset.insert_subset_insert _ Finset.inter_subset_left
  refine ⟨⟨p.initial.off.mono_left hh,p.initial.off.mono_left ((verts_mono ht).trans hh),Finset.Subset.refl _,
    h.clear,hh.trans p.initial.subset,?_,h.oldLabels,fun _ => h.capable h.usable,h.linear⟩,
    Finset.mem_insert_self ..,h.sub,fun _ h₁ h₂ => (h₂ (Finset.mem_insert_of_mem h₁)).elim,h.cost.le,
    fun hn => (hn (Finset.mem_insert_self ..)).elim⟩
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl|hg
  · rw [h.size];decide
  exact p.initial.sizes _ hg

lemma travel (hn : n = 5 ∨ n = 6) (hs : p.stern n ⊆ f) (he : e = p.left ∨ e = p.right) :
    p.sailing (p.dye e C₁) M₁ ∅ {p.back n} n := by
  refine h.gain.launch hn he (Finset.mem_singleton_self _) (fun _ hg _ => Finset.mem_insert_of_mem hg) ?_
  intro i hi
  have hid : Disjoint ({f} : Family α) p.mid := by simp [p.emptyRoad h.sub]
  have hd := deg_union hid i
  rw [Finset.singleton_union,←h.all,deg_single] at hd
  have hn' := p.nearby hn hi
  rw [deg_single] at hn'
  by_cases ht : i ∈ p.stern n
  · rw [ite_eq_left ht] at hn'
    rw [ite_eq_left (hs ht)] at hd
    omega
  rw [ite_eq_right ht] at hn'
  omega
end Refit

end Fleet
end Liu757


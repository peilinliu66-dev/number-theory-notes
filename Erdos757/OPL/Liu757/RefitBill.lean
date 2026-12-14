module

public import OPL.Liu757.Refit

@[expose] public section

/-!
# Sharp slot inequality for triple insertion, with no exceptional links or ghost positions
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


namespace Refit
variable {p : Fleet α} (h : p.Refit f)
local notation "B₁" => insert f p.d.sand
local notation "C₁" => insert f p.d.board
local notation "M₁" => p.across B₁
include h


lemma missing (hr : Reduces M₁ P) (hs : p.stern n ⊆ f) :
    p.back n ∉ links (p.ramp n) (native (p.ramp n) (verts p.d.core) P) := by
  intro hh
  obtain ⟨i,hi,hx⟩ := Finset.not_disjoint_iff.mp (mem_links.mp hh).2.2
  have hn := Finset.disjoint_left.mp (native_disj ..) hx
  have hf : f ∈ newRows (p.ramp n) (verts p.d.core) P :=
    Finset.mem_sdiff.mpr ⟨h.gain.essential hr,by rw [p.rampDel];exact h.clear⟩
  exact Finset.disjoint_left.mp (hr.new_disj ..) hx
    (subset_verts hf (hs ((p.rearMeet hn n).mp hi)))

lemma limits (hr : Reduces M₁ P) :
    (p.gone M₁ P).card ≤ (p.far P f).card ∧
    (p.gone M₁ P).card ≤ 1 ∧ rips M₁ P = 0 := by
  obtain ⟨e,he,ht⟩ := p.selectArm P
  obtain ⟨n,hn,hs⟩ := h.pilot
  have hv := h.travel hn hs he
  have hi := h.gain.inequality hn hr he ht hv (c:=6) (.inl rfl)
  have ha := Voyage.missed hv hr.toPacking (Finset.mem_singleton_self _) (h.missing hr hs)
  have hb := p.far_one hr.toPacking f
  simp only [Finset.erase_singleton,Finset.card_empty,Nat.add_zero] at ha
  have h0 : (pos (∅ : Family α) (verts (total P))).card = 0 := by simp [pos]
  rw [h0] at hi
  unfold allowance gone at *
  omega

omit h in
lemma missedRow (hg : g ∈ M₁) (hn : g ≠ p.d.top) (hh : g ∉ p.gone M₁ P) : g ∈ total P :=
  Classical.byContradiction fun hx => hh (Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨hg,by simpa using hn⟩,hx⟩)

omit h in
lemma retainedArm (hg : g ∈ p.jaws) (hh : g ∉ p.gone M₁ P) : g ∈ total P :=
  missedRow (Finset.mem_union_left _ (Finset.mem_insert_of_mem hg)) (fun hn => p.out (hn ▸ hg)) hh

omit h in
lemma retainedSand (hg : g ∈ p.d.sand) (hh : g ∉ p.gone M₁ P) : g ∈ total P :=
  missedRow (Finset.mem_union_right _ (Finset.mem_insert_of_mem hg))
    (fun hn => p.topfree (Finset.mem_union_right _ (hn ▸ hg))) hh

lemma alive (hr : Reduces M₁ P) (hrun : Runway p.d.board U V F)
    (hs : U ⊆ f) (hv : V ⊆ g) (hg : g ∈ p.jaws) (hf : 0 < (p.far P f).card) :
    g ∈ p.gone M₁ P := by
  by_contra hh
  have hx : ∀ i ∈ V, p.hot P i := fun _ hi => p.heated (retainedArm hg hh)
    (p.fouls (Finset.mem_insert_of_mem hg)) _ (hv hi)
  have H {e : Finset α} (he : e ∈ F) (ht : Tether U V e) : e ∈ p.gone M₁ P := by
    by_contra hm
    have hq := retainedSand (Finset.mem_inter.mp (hrun.forward.sub he)).1 hm
    obtain ⟨i,hi,hj⟩ := p.crossOver hr.toPacking hq ht hx
    exact p.farCold hr.toPacking hf (hs hi) hj
  obtain ⟨a,ha,b,hb,hne,h1,h2⟩ := hrun.bridges
  exact hne (Finset.card_le_one.mp (h.limits hr).2.1 _ (H ha h1) _ (H hb h2))
end Refit

end Fleet
end Liu757


module

public import OPL.Liu757.Helm

@[expose] public section

/-!
# Original arm terminals and their destinations under the merge
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dock
variable {d : Dock α} {σ : Finset α → Finset α} {Δ : Family α} {c : ℕ}
attribute [local irreducible] f7

def secure (d : Dock α) : Prop := Wheel d.O d.E d.Q d.Z d.core

def hoops (d : Dock α) (D : Family α) :=
  ((verts d.core).erase d.hub).filter (fun i => d.collapse i ∈ verts D)

lemma hoop_iff : v ∈ d.hoops D ↔ v ∈ verts d.core ∧ v ≠ d.hub ∧ d.collapse v ∈ verts D := by
  simp [hoops,and_assoc,and_left_comm,and_comm]

lemma rim_low (d : Dock α) (hv : v ∈ verts d.core) (hn : v ≠ d.hub) : v ∈ endsC d.core := by
  rw [d.names] at hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  exact d.low (fun he => hn (by subst i;rfl))

lemma leave (d : Dock α) (he : e ∈ d.sand) (hi : x ∈ e) : x ∉ verts d.core :=
  Finset.disjoint_left.mp (mem_del.mp he).2 hi

lemma no_land_inside (d : Dock α) (he : e ∈ d.land) (ho : e ∈ d.O) :
    ∃ x ∈ e, x ∉ verts d.core := by
  by_contra! ha
  let U : Finset (Fin 7) := {1,3,5}
  let V : Finset (Fin 7) := {2,4,6}
  have hr : ∀ i : Fin 7, i ≠ 0 → i ∈ U ∨ i ∈ V := by unfold U V;decide
  have hu : U ∈ f7 := by unfold U; exact (show ({1,3,5}:Finset (Fin 7)) ∈ f7 by
    unfold f7;decide)
  have hv : V ∈ f7 := by unfold V f7;decide
  have hh : ∀ Z ∈ d.core, (e ∩ Z).card ≤ 1 := fun Z hz =>
    d.src.lin.linear _ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp he).1,ho⟩) _ (d.sub hz)
      (fun h' => (Finset.mem_sdiff.mp he).2 (h'.symm ▸ hz))
  have hs : e ⊆ (e ∩ U.image d.ρ) ∪ (e ∩ V.image d.ρ) := by
    intro i hi
    have hh := ha i hi
    rw [d.names] at hh
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hh
    rcases hr j (fun h => d.no_hub he (h ▸ hi)) with hj|hj
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hi,Finset.mem_image_of_mem _ hj⟩)
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hi,Finset.mem_image_of_mem _ hj⟩)
  have hg := ((Finset.card_le_card hs).trans (Finset.card_union_le ..)).trans
    (Nat.add_le_add (hh _ (Finset.mem_image_of_mem _ hu)) (hh _ (Finset.mem_image_of_mem _ hv)))
  rw [d.src.lin.card3 _ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp he).1,ho⟩)] at hg
  omega

lemma high_shore (h : d.secure) (he : e ∈ d.land) (hv : v ∈ e) (hi : v ∈ verts d.core) :
    e ∈ d.O ∧ ∀ x ∈ e, x ∉ verts d.core → 3 ≤ deg d.E x := by
  have hw := Wheel.calm h (d.rim_low hi (fun hh => d.no_hub he (by subst v;exact hv)))
  have hh := mem_fan.mpr ⟨(Finset.mem_sdiff.mp he).1,hv⟩
  exact ⟨hw.ordinary hh, fun _ hx hn => hw.away hh hx (fun heq => hn (heq.symm ▸ hi))⟩

lemma shore (h : d.secure) (he : e ∈ d.land) : ∃ x ∈ e, x ∉ verts d.core := by
  obtain ⟨x,hx⟩ := d.src.piece.clean _ (Finset.mem_sdiff.mp he).1
  by_cases hc : x ∈ verts d.core
  · exact d.no_land_inside he (high_shore h he hx hc).1
  exact ⟨x,hx,hc⟩

structure Berthed (d : Dock α) (P : Collection α) : Prop where
  red : Reduces d.deck P
  seats : ∀ e ∈ d.land, ∃ D ∈ P, d.close e ⊆ verts D

namespace Berthed
variable (h : Berthed d P)
include h

lemma contained (hd : D ∈ P) (he : e ∈ d.land) (hx : x ∈ d.close e) (hv : x ∈ verts D) :
    d.close e ⊆ verts D := by
  obtain ⟨B,hb,hs⟩ := h.seats _ he
  have hh : D = B := by
    by_contra hn
    exact Finset.disjoint_left.mp (h.red.disj hd hb hn) hv (hs hx)
  exact hh.symm ▸ hs

lemma elsewhere (hw : d.secure) (hd : D ∈ P) : ∃ v ∈ verts D, v ∉ verts d.core := by
  have hit : ∀ e ∈ d.land, ∀ x ∈ d.close e, x ∈ verts D → ∃ v ∈ verts D, v ∉ verts d.core := by
    intro e he x hx hy
    obtain ⟨v,hv,hn⟩ := shore hw he
    exact ⟨v,h.contained hd he hx hy (d.into hv (fun hh => hn (by subst v; exact d.loc 4))),hn⟩
  obtain ⟨e,he⟩ := (h.red.piece _ hd).ne
  rcases Finset.mem_union.mp (h.red.sub (sub_total hd he)) with hg|hg
  · rcases Finset.mem_insert.mp hg with rfl|hh
    · obtain ⟨a,ha⟩ := d.root (show (2 : Fin 7) ≠ 0 by decide)
      exact hit _ ha.edge _ (d.into ha.tip (d.nodup (by decide))) (subset_verts he (by simp [top]))
    rw [Finset.mem_singleton.mp hh] at he
    obtain ⟨a,ha⟩ := d.root (show (5 : Fin 7) ≠ 0 by decide)
    exact hit _ ha.edge _ (d.into ha.tip (d.nodup (by decide))) (subset_verts he (by simp [foot]))
  obtain ⟨f,hf,heq⟩ := Finset.mem_image.mp hg
  subst e
  obtain ⟨x,hx⟩ := (h.red.piece _ hd).clean _ he
  exact hit _ hf _ hx (subset_verts he hx)

end Berthed
end Dock
end Liu757

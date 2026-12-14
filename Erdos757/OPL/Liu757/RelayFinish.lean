module

public import OPL.Liu757.RelayEnd

@[expose] public section

/-!
# The unique attachment cannot feed a critical piece
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Relay
variable (h : Relay O E Q Z C x u v y z T e f g)
local notation "A₁" => anchor x u f
local notation "A₂" => anchor x v g
local notation "K₀" => carryOn E C f g
local notation "W₀" => carried E C x u v f g
local notation "J₀" => (oldLabel O K₀)
local notation "φ₀" => shiftArms x u v f g
include h

lemma solo_nonempty (hp : Reduces W₀ P) (hd : D ∈ P) (hi : i ∈ endsC C) (hk : I ∈ K₀)
    (ha : Pendant D I i) : (D.erase I).Nonempty := by
  obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp (keep hk)
  obtain ⟨j,hj,hne⟩ := Finset.exists_mem_ne (show 1 < I.card from h.large hu) i
  have hl := (h.calm hi).away (mem_fan.mpr ⟨hu,ha.tip⟩) hj hne
  have hnot : j ∉ verts C := fun hv =>
    hne (h.sep I (keep hk) j hj i ha.tip hv (mem_endsC.mp hi).1)
  have hj' := hl.trans (h.external hnot)
  by_contra hc
  have hs : (W₀).filter (j ∈ ·) ⊆ insert I (W₀ \ total P) := by
    intro F hF
    obtain ⟨hw,hf⟩ := Finset.mem_filter.mp hF
    by_cases ht : F ∈ total P
    · have hv := hp.toPacking.used hd ht (subset_verts ha.edge hj) hf
      exact Finset.mem_insert.mpr (.inl (Classical.byContradiction fun hne' =>
        hc ⟨F,Finset.mem_erase.mpr ⟨hne',hv⟩⟩))
    exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hw,ht⟩)
  have hl' := (Finset.card_le_card hs).trans (Finset.card_insert_le ..)
  have hh := (h.cap hp).1
  unfold deg at hj'
  omega

lemma exit (hi : i ∈ endsC C) (hb : B ⊆ del E (verts C)) (hn : B.Nonempty) :
    2 ≤ (Inc (del E {i} \ B) (verts B)).card := by
  have hv := (mem_endsC.mp hi).1
  have hnot : ∀ j ∈ verts B, j ∉ verts C := by
    intro j hj
    obtain ⟨a,ha,hj'⟩ := mem_verts.mp hj
    exact Finset.disjoint_left.mp (mem_del.mp (hb ha)).2 hj'
  have hs : B ⊆ del E {i} := by
    intro j hj
    exact mem_del.mpr ⟨(mem_del.mp (hb hj)).1,Finset.disjoint_singleton_right.mpr
      (fun ht => hnot _ (subset_verts hj ht) hv)⟩
  have hu := inc_card_add_del C {i}
  rw [inc_singleton,(mem_endsC.mp hi).2,h.six] at hu
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (del C {i}).card by omega)
  obtain ⟨ha,ht⟩ := mem_del.mp ha
  have he := h.base.inside ha
  have hn' : a ∉ B := by
    obtain ⟨j,hj⟩ := h.piece.clean a he
    exact fun h' => hnot j (subset_verts h' hj) (subset_verts ha hj)
  exact (h.calm hi).unit.no_bridge (fun _ hx => h.admiss.size _ (del_subset _ _ hx)) hs hn
    (mem_del.mpr ⟨he,ht⟩) hn' (Finset.disjoint_left.mpr fun j hj hk =>
      hnot j hk (subset_verts ha hj))

lemma bridge_return (hp : Reduces W₀ P) (hd : D ∈ P) (hx : x ∉ verts D)
    (ha : Pendant D I i) (hb : D.erase I ⊆ del E (verts C)) :
    (Inc (del E {i} \ D.erase I) (verts (D.erase I))).card ≤ (W₀ \ total P).card := by
  let H := Inc (del E {i} \ D.erase I) (verts (D.erase I))
  have htrace : ∀ J ∈ H, J ∈ E \ C ∧ φ₀ J ∈ W₀ \ total P := by
    intro J hJ
    obtain ⟨hjn,hj⟩ := mem_inc.mp hJ
    obtain ⟨hdel,hnot⟩ := Finset.mem_sdiff.mp hjn
    obtain ⟨j,hj,hv⟩ := Finset.not_disjoint_iff.mp hj
    obtain ⟨a,ha',hj'⟩ := mem_verts.mp hv
    have ho := Finset.disjoint_left.mp (mem_del.mp (hb ha')).2 hj'
    have hu : J ∈ E \ C := Finset.mem_sdiff.mpr ⟨(mem_del.mp hdel).1,
      fun h' => ho (subset_verts h' hj)⟩
    obtain ⟨hw,hit,hr⟩ := h.changed hu
    refine ⟨hu,Finset.mem_sdiff.mpr ⟨hw,?_⟩⟩
    intro ht
    have haD := hp.toPacking.used hd ht (verts_mono (Finset.erase_subset ..) hv) (hit j hj ho)
    have he := hr (keep (old_piece ((sub_total hd).trans hp.sub) hx haD))
    have hne : J ≠ I := fun hh =>
      Finset.disjoint_singleton_right.mp (mem_del.mp hdel).2 (hh.symm ▸ ha.tip)
    exact hnot (Finset.mem_erase.mpr ⟨hne,he ▸ haD⟩)
  exact Finset.card_le_card_of_injOn φ₀ (fun _ hJ => (htrace _ hJ).2)
    (fun _ hi _ hj => h.faithful (htrace _ hi).1 (htrace _ hj).1)

lemma impossible : False := by
  obtain ⟨P,hp⟩ := h.ready.clean.reduce
  obtain ⟨D,hd,hx,i,hi,I,hk,ha,hb⟩ := h.solo hp
  have hn := h.solo_nonempty hp hd hi hk ha
  have hh := (h.exit hi hb hn).trans ((h.bridge_return hp hd hx ha hb).trans (h.cap hp).1)
  omega

end Relay

attribute [local irreducible] q8

lemma Glow.no_q8 (h : Glow O E Q Z) : Q8Free (E ∩ O) := by
  apply q8_iff.mpr
  intro ρ hi hs
  obtain ⟨d,hd⟩ := h.gear hi hs
  obtain ⟨e,f,g,hg⟩ := hd.medal.relay
  exact hg.impossible

end Liu757

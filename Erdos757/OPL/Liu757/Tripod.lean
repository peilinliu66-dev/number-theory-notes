module

public import OPL.Liu757.SmallSide

@[expose] public section

/-!
# Two single sides would give F₇
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {C : Family α}


lemma fork7 (ho : InQ E) {u p q : α}
    (hu : u ∈ U) (hp : p ∈ U) (hq : q ∈ U) (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
    (hd : Disjoint U V) (hv : v ∉ U) (hv' : v ∉ V)
    (h₁ : u ≠ p) (h₂ : u ≠ q) (h₃ : p ≠ q)
    (h₄ : x ≠ y) (h₅ : x ≠ z) (h₆ : y ≠ z)
    (h₇ : {v,u,x} ∈ E) (h₈ : {v,p,y} ∈ E) (h₉ : {v,q,z} ∈ E)
    (h₁₀ : {u,p,q} ∈ E) (h₁₁ : {x,y,z} ∈ E) : False := by
  let j : Fin 7 → α
    | 0 => v
    | 1 => u
    | 2 => x
    | 3 => p
    | 4 => y
    | 5 => q
    | _ => z
  apply ho.f7 j _ ⟨h₇,h₈,h₉,h₁₀,h₁₁⟩
  have hxy : ∀ a ∈ U, ∀ b ∈ V, a ≠ b := fun a ha b hb heq =>
    Finset.disjoint_left.mp hd ha (heq.symm ▸ hb)
  have hn : ∀ a ∈ U, a ≠ v := fun a ha heq => hv (heq ▸ ha)
  have hn' : ∀ a ∈ V, a ≠ v := fun a ha heq => hv' (heq ▸ ha)
  intro a b heq
  have hl := hn _ hu
  have hl' := hn _ hp
  have hl'' := hn _ hq
  have hr := hn' _ hx
  have hr' := hn' _ hy
  have hr'' := hn' _ hz
  have h0_0 := hxy _ hu _ hx
  have h0_1 := hxy _ hu _ hy
  have h0_2 := hxy _ hu _ hz
  have h1_0 := hxy _ hp _ hx
  have h1_1 := hxy _ hp _ hy
  have h1_2 := hxy _ hp _ hz
  have h2_0 := hxy _ hq _ hx
  have h2_1 := hxy _ hq _ hy
  have h2_2 := hxy _ hq _ hz
  fin_cases a <;> fin_cases b <;> first | rfl | have heq' := heq.symm;contradiction

namespace Bicut

variable (h : Bicut O E v B C)
include h


lemma triple_in (ha : B.card = 1) (hx : x ∈ verts B) (hy : y ∈ verts B) (hz : z ∈ verts B)
    (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) : {x,y,z} ∈ E ∩ O := by
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp ha
  have hb : e ∈ B := by simp [he]
  have hh := h.high.size (h.proper.1 hb)
  have hsub : ({x,y,z} : Finset α) ⊆ e := by
    simp [verts,he] at hx hy hz
    exact Finset.insert_subset hx (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hz))
  rw [Finset.eq_of_subset_of_card_le hsub (by rw [hh,Finset.card_insert_of_notMem
    (by simp [h₁,h₂]),Finset.card_pair h₃])]
  exact Finset.mem_inter.mpr ⟨h.proper.1 hb,h.mono ha hb⟩

lemma unequal (he : e ∈ fan E v) (hf : f ∈ fan E v) (hne : e ≠ f)
    (hx : x ∈ e) (hy : y ∈ f) (hb : x ∈ verts B) : x ≠ y :=
  fun heq => h.away (h.distinct he hf hne hx (heq.symm ▸ hy) ▸ hb)

lemma tripod_edge (he : e ∈ fan E v) (hx : x ∈ e) (hb : x ∈ verts B)
    (hy : y ∈ e) (hc : y ∈ verts C) : {v,x,y} ∈ E ∩ O := by
  rw [←h.assemble he hx hb hy hc]
  exact Finset.mem_inter.mpr ⟨(mem_fan.mp he).1,h.site.ordinary he⟩

lemma not_tiny (ht : B.card = 1) : 1 < C.card := by
  by_contra! hn
  have hk := hn.antisymm (Finset.card_pos.mpr h.flip.piece.ne)
  obtain ⟨e,f,g,hef,heg,hfg,hs⟩ := Finset.card_eq_three.mp h.site.fan_size
  have he : e ∈ fan E v := by simp [hs]
  have hf : f ∈ fan E v := by simp [hs]
  have hg : g ∈ fan E v := by simp [hs]
  obtain ⟨a,ha,ha',_⟩ := h.single he
  obtain ⟨b,hb,hb',_⟩ := h.single hf
  obtain ⟨c,hc,hc',_⟩ := h.single hg
  obtain ⟨x,hx,hx',_⟩ := h.flip.single he
  obtain ⟨y,hy,hy',_⟩ := h.flip.single hf
  obtain ⟨z,hz,hz',_⟩ := h.flip.single hg
  have h₁ := h.unequal he hf hef ha hb ha'
  have h₂ := h.unequal he hg heg ha hc ha'
  have h₃ := h.unequal hf hg hfg hb hc hb'
  have h₄ := h.flip.unequal he hf hef hx hy hx'
  have h₅ := h.flip.unequal he hg heg hx hz hx'
  have h₆ := h.flip.unequal hf hg hfg hy hz hy'
  exact fork7 h.high.admiss.ordinary ha' hb' hc' hx' hy' hz' h.disj h.away h.flip.away
    h₁ h₂ h₃ h₄ h₅ h₆ (h.tripod_edge he ha ha' hx hx') (h.tripod_edge hf hb hb' hy hy')
    (h.tripod_edge hg hc hc' hz hz') (h.triple_in ht ha' hb' hc' h₁ h₂ h₃)
    (h.flip.triple_in hk hx' hy' hz' h₄ h₅ h₆)

end Bicut
end Liu757

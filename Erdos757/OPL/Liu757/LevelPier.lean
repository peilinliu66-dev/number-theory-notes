module

public import OPL.Liu757.WatchLamps

@[expose] public section

/-!
# The second rail is cubic; §15.1 is complete
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma Panel.lastBlock (h : Panel O E P) (hd : D ∈ P)
    (hlinks : (links E (P.erase D)).card ≤ 2) :
    P = {D} ∨ ∃ F ∈ P, D ≠ F ∧ P = {D,F} ∧ seats E F = 1 := by
  have hh := Finset.erase_subset D P
  rcases (P.erase D).eq_empty_or_nonempty with hem|hne
  · apply Or.inl
    exact (Finset.insert_erase hd).symm.trans (by rw [hem];rfl)
  have hu := (h.pack.mono hh).strict (c:=seats E)
    (fun G hg => h.inside _ (hh hg)) h.sharp.piece hne (fun _ hb => h.cap (hh hb))
  have hs : ∑ _G ∈ P.erase D, 1 ≤ ∑ G ∈ P.erase D, seats E G :=
    Finset.sum_le_sum (fun _ hg => (h.seat_bounds (hh hg)).1)
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_one] at hs
  have := Finset.card_pos.mpr hne
  obtain ⟨F,hF⟩ := Finset.card_eq_one.mp (show (P.erase D).card = 1 by omega)
  have hf : F ∈ P.erase D := by simp [hF]
  have hn := (Finset.mem_erase.mp hf).1.symm
  rw [hF,Finset.sum_singleton] at hu
  rw [hF] at hlinks
  have := (h.seat_bounds (hh hf)).1
  exact .inr ⟨F,hh hf,hn,(Finset.insert_erase hd).symm.trans (by rw [hF]),by omega⟩

lemma Panel.noLink (h : Panel O E P) (hd : D ∈ P) (hn : x ∉ verts (total P))
    (hx : e ⊆ insert x (verts D)) : e ∉ links E (P.erase D) := by
  intro he
  obtain ⟨B,hb,hh⟩ := touches.mp (mem_links.mp he).2.2
  obtain ⟨hne,hb'⟩ := Finset.mem_erase.mp hb
  obtain ⟨i,hi,hi'⟩ := Finset.not_disjoint_iff.mp hh
  rcases Finset.mem_insert.mp (hx hi) with rfl|hi
  · exact hn (verts_mono (sub_total hb') hi')
  exact Finset.disjoint_left.mp (h.pack.disj hb' hd hne) hi' hi

namespace Ashore
variable [Infinite α] {d : Quay α} (h : Ashore d (d.ρ 2) P D)
include h

lemma rimFour : (rejected d.E P).card = 4 := by
  have := h.rimPrice
  have hs := h.slack h.picked
  have := h.seat_bounds h.picked
  have := h.strict h.positive
  have := h.limits.1
  unfold drag at hs
  omega

lemma rimLinks : (links d.E (P.erase D)).card ≤ 2 := by
  have he := h.min_reject (h.rimFour.trans h.four.symm)
  have hk {e : Finset α} (hf : e ∈ d.spokes) (hh : d.ρ 2 ∉ e) : e ∈ D := by
    apply h.kept hf
    by_contra hn
    have hr : e ∈ rejected d.E P := Finset.mem_sdiff.mpr
      ⟨(mem_fan.mp (d.fanSpokes hf)).1,hn⟩
    rw [←he] at hr
    exact hh (mem_fan.mp hr).2
  have ht := hk (show d.sTwo ∈ d.spokes from by simp [Quay.spokes])
    (by simp [Quay.sTwo,d.name])
  have hz := hk (show d.sThree ∈ d.spokes from by simp [Quay.spokes])
    (by simp [Quay.sThree,d.name])
  have h1 : d.sOne ⊆ insert (d.ρ 2) (verts D) := by
    simp [Quay.sOne,Finset.insert_subset_iff,h.keptHub,subset_verts h.mark d.oneYes]
  have h2 : d.bar ⊆ insert (d.ρ 2) (verts D) := by
    simp [Quay.bar,Finset.insert_subset_iff,show d.ρ 4 ∈ verts D from
      subset_verts ht (by simp [Quay.sTwo]),show d.ρ 6 ∈ verts D from
      subset_verts hz (by simp [Quay.sThree])]
  have hn : d.ρ 2 ∉ verts (total P) := Finset.disjoint_right.mp h.dis (by simp)
  have hi : ({d.sOne,d.bar} : Family α) ⊆ rejected d.E P :=
    Finset.insert_subset h.lostOne (Finset.singleton_subset_iff.mpr h.lostBar)
  have hne : d.sOne ≠ d.bar := fun hh => d.barNo (hh ▸ d.oneNo)
  have hs : links d.E (P.erase D) ⊆ rejected d.E P \ {d.sOne,d.bar} := by
    intro e hem
    refine Finset.mem_sdiff.mpr ⟨(mem_links.mp (h.pack.links_mono
      (Finset.erase_subset D P) hem)).elim (fun hi hh => Finset.mem_sdiff.mpr ⟨hi,hh.1⟩),?_⟩
    intro hn'
    rcases Finset.mem_insert.mp hn' with rfl|hh
    · exact h.noLink h.picked hn h1 hem
    exact h.noLink h.picked hn h2 ((Finset.mem_singleton.mp hh) ▸ hem)
  have hc := Finset.card_sdiff_add_card_eq_card hi
  simp only [Finset.card_insert_of_notMem (show d.sOne ∉ ({d.bar} : Family α) by simpa),
    Finset.card_singleton,h.rimFour] at hc
  exact (Finset.card_le_card hs).trans (by omega)

lemma noRim : False := by
  have h1 := h.rimPrice
  have h2 := h.fourDarkCost
  have h3 := h.rimFour
  have h4 := h.floor
  have h5 := h.upper
  have h6 := h.four
  rcases h.lastBlock h.picked h.rimLinks with hp|⟨F,hf,hn,hp,hs⟩
  · rw [show total P = D by rw [hp,total_singleton]] at h4 h5
    omega
  obtain ⟨ht,_,hv⟩ := h.pairEqs hn hp
  have hh := h.i hf
  have hy : 2 ≤ pot d.Q F := by omega
  have := h.five hf hs hy
  omega

end Ashore

namespace Quay
variable [Infinite α] (d : Quay α)

lemma opposite : deg d.E (d.ρ 2) = 3 := by
  have hl := d.ctx.highNeighbors d.oneYes d.oneIn (by simp [sOne])
    (show d.ρ 2 ∈ d.sOne by simp [sOne]) (by simp [d.name])
  have hu := d.ctx.degree (d.here 2)
  by_contra hh
  obtain ⟨P,D,h⟩ := d.reduce (d.here 2) (by simp [d.mark,d.name]) (by omega)
  exact h.noRim

lemma full (i : Fin 7) : deg d.E (d.ρ i) = 3 := by
  fin_cases i
  · exact d.centre
  · exact (d.ctx.cubic d.oneYes).1
  · exact d.opposite
  · exact (d.ctx.cubic d.twoYes).1
  · exact d.rotate.opposite
  · exact (d.ctx.cubic d.threeYes).1
  · exact d.rotate.rotate.opposite

def dock : Dock α := ⟨d.O,d.E,d.Q,d.Z,d.ρ,d.ctx.toGlow,d.inj,d.ctx.first.sub,d.full⟩

end Quay
end Liu757

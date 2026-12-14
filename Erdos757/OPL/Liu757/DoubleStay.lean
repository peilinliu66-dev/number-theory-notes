module

public import OPL.Liu757.Bypass

@[expose] public section

/-!
# The two surviving components at a four-valent centre
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma Panel.twoLinks (h : Panel O E P) (hd : D ∈ P) :
    seats E D < (Inc (E \ D) (verts D)).card := by
  have hs' : Inside E {D} := by simpa [Inside] using h.inside _ hd
  have hk := (h.pack.piece _ hd).singleton.strict (c:=seats E) hs' h.sharp.piece
    (Finset.singleton_nonempty D) (by simpa using h.cap hd)
  simpa [links] using hk

lemma Panel.pricePair (h : Panel O E P) (hd : D ∈ P) (hf : F ∈ P) (hn : D ≠ F) :
    (ports E D).card + (ports E F).card ≤ (ports E (total P)).card ∧
    seats E D + seats E F ≤ assignments E P ∧
    (seats E D + seats E F = assignments E P → P = {D,F}) := by
  have hs : ({D,F} : Collection α) ⊆ P := Finset.insert_subset hd (Finset.singleton_subset_iff.mpr hf)
  have hr := Finset.sum_le_sum_of_subset hs (f:=fun B => (ports E B).card)
  rw [Finset.sum_insert (by simpa using hn),Finset.sum_singleton,h.pack.total_ports] at hr
  have ht := Finset.sum_le_sum_of_subset hs (f:=seats E)
  rw [Finset.sum_insert (by simpa using hn),Finset.sum_singleton] at ht
  refine ⟨hr,ht,fun hk => (Finset.Subset.antisymm hs ?_).symm⟩
  intro B hb
  by_contra hm
  have hm' := Finset.sum_le_sum_of_subset (Finset.insert_subset hb hs) (f:=seats E)
  rw [Finset.sum_insert hm,Finset.sum_insert (by simpa using hn),Finset.sum_singleton] at hm'
  have := h.seat_bounds hb
  unfold assignments at hk
  omega

lemma Panel.pairEqs (h : Panel O E P) (hn : D ≠ F) (hp : P = {D,F}) :
    pot O (total P) = pot O D + pot O F ∧ τ (total P) = τ D + τ F ∧
    (ports E D).card + (ports E F).card = (ports E (total P)).card := by
  have hh : (ports E (total P)).card = ∑ G ∈ P, (ports E G).card := (h.pack.total_ports E).symm
  rw [h.pack.pot,h.pack.t,hh,hp]
  simp [hn]

namespace Ashore
variable {d : Quay α} (h : Ashore d (d.ρ 0) P D)
include h

lemma spokesOff : d.spokes ⊆ rejected d.E P := d.fanSpokes.trans h.incident

lemma secondFive (hr : (rejected d.E P).card = 5)
    (hs : Saturated d.E P) (hk : pot d.Q D = 2) (ht : seats d.E D = 2) :
    ∃ F ∈ P, D ≠ F ∧ P = {D,F} ∧ 3 ≤ pot d.Q F ∧ (ports d.E F).card ≤ 7 := by
  have hi := h.floor
  have hw := h.fourEyes
  have hu := h.upper
  have hc := h.four
  have ha : assignments d.E P = 4 := by unfold Saturated at hs;omega
  obtain ⟨F,hf,hb⟩ := h.heavy (by omega)
  have hn : D ≠ F := fun he => by rw [←he] at hb;omega
  obtain ⟨hh,he,hk'⟩ := h.pricePair h.picked hf hn
  have h1 := h.seat_bounds hf
  have h2 : seats d.E F = 2 := by
    by_contra hn'
    have := h.seven hs hr.le hf (by omega) (by omega)
    have := h.spare hf
    omega
  exact ⟨F,hf,hn,hk' (by omega),by omega,by omega⟩

lemma anchorFour (hr : (rejected d.E P).card = 4) :
    ∃ g, g ∈ rejected d.E P ∧ g ∉ d.spokes ∧ rejected d.E P = insert g d.spokes ∧
      d.ρ 0 ∈ g := by
  have hs := h.spokesOff
  have hc := Finset.card_sdiff_add_card_eq_card hs
  rw [d.spokeCard] at hc
  obtain ⟨g,hg⟩ := Finset.card_pos.mp (show 0 < (rejected d.E P \ d.spokes).card by omega)
  obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp hg
  have h0 := h.four
  refine ⟨g,hg,hn,(Finset.eq_of_subset_of_card_le (Finset.insert_subset hg hs) ?_).symm,?_⟩
  · rw [Finset.card_insert_of_notMem hn,d.spokeCard,hr]
  rw [←h.min_reject (by omega)] at hg
  exact (mem_fan.mp hg).2

lemma fourBar (hr : (rejected d.E P).card = 4) : d.bar ∈ total P := by
  by_contra hn
  have hg : d.bar ∈ rejected d.E P := Finset.mem_sdiff.mpr ⟨d.barIn,hn⟩
  rw [←h.min_reject (hr.trans h.four.symm)] at hg
  exact d.barNo (mem_fan.mp hg).2

lemma spokeCommon (hf : F ∈ P) (hn : D ≠ F) (he : e ∈ d.spokes) :
    e ∩ verts F ⊆ d.bar := by
  intro i hi
  obtain ⟨hi,hv⟩ := Finset.mem_inter.mp hi
  have hi' : i ∈ d.Z ∨ i ∈ d.bar ∨ i = d.ρ 0 := by
    simp only [Quay.spokes,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl <;>
      simp only [d.mark,Quay.bar,Quay.sOne,Quay.sTwo,Quay.sThree,Finset.mem_insert,
        Finset.mem_singleton] at hi ⊢ <;> tauto
  rcases hi' with hz|hb|rfl
  · exact (Finset.disjoint_left.mp (h.pack.disj h.picked hf hn) (subset_verts h.mark hz) hv).elim
  · exact hb
  exact (Finset.disjoint_right.mp h.dis (Finset.mem_singleton_self _)
    (verts_mono (sub_total hf) hv)).elim

lemma secondFour (hr : (rejected d.E P).card = 4) :
    ∃ F ∈ P, D ≠ F ∧ P = {D,F} ∧ d.bar ∈ F := by
  obtain ⟨F,hf,hbar⟩ := mem_total.mp (h.fourBar hr)
  obtain ⟨g,hg,hn,hR,_⟩ := h.anchorFour hr
  have hu {B} (hb : B ∈ P) : B = D ∨ B = F := by
    by_contra! hne
    have hs : Inc (d.E \ B) (verts B) ⊆ {g} := by
      intro f he
      obtain ⟨he,hd⟩ := mem_inc.mp he
      obtain ⟨p,hp,rfl⟩ := port_at he hd
      have hh := h.port_row hb hp
      rw [hR] at hh
      rcases Finset.mem_insert.mp hh with hh|hh
      · exact Finset.mem_singleton.mpr hh
      have hpi := h.spokeCommon hb (Ne.symm hne.1) hh (Finset.mem_inter.mpr
        ⟨(mem_ports.mp hp).2.2,(mem_ports.mp hp).2.1⟩)
      exact (Finset.disjoint_left.mp (h.pack.disj hb hf hne.2) (mem_ports.mp hp).2.1
        (subset_verts hbar hpi)).elim
    have := Finset.card_le_card hs
    rw [Finset.card_singleton] at this
    have := h.twoLinks hb
    have := h.seat_bounds hb
    omega
  have he : P = {D,F} := Finset.Subset.antisymm (fun _ hb =>
    Finset.mem_insert.mpr ((hu hb).imp_right Finset.mem_singleton.mpr)) (Finset.insert_subset h.picked (Finset.singleton_subset_iff.mpr hf))
  refine ⟨F,hf,?_,he,hbar⟩
  intro hn'
  have ht : total P = D := by simp [he,←hn']
  have h₁ := h.floor
  have h₂ := h.upper
  rw [ht] at h₁ h₂
  have := h.four
  have := h.eyesPrice
  have := (h.block_price h.picked).1
  rcases (h.good D h.picked).bound with hx|⟨hp,_⟩
  · unfold excess at hx;omega
  omega

end Ashore
end Liu757

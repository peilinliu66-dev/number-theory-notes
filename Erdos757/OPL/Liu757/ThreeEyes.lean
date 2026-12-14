module

public import OPL.Liu757.Ashore

@[expose] public section

/-!
# Three unseen contacts at the centre
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


namespace Quay
variable (d : Quay α)

def eyes : Finset (Port α) := {(d.sOne,d.ρ 1),(d.sTwo,d.ρ 3),(d.sThree,d.ρ 5)}
def spokes : Family α := {d.sOne,d.sTwo,d.sThree}

lemma barOut : Disjoint d.bar d.Z := by
  simp [bar,d.mark,d.name]

lemma barNo : d.ρ 0 ∉ d.bar := by simp [bar,d.name]
lemma oneYes : d.ρ 1 ∈ d.Z := by simp [d.mark]
lemma twoYes : d.ρ 3 ∈ d.Z := by simp [d.mark]
lemma threeYes : d.ρ 5 ∈ d.Z := by simp [d.mark]
lemma oneNo : d.ρ 0 ∈ d.sOne := by simp [sOne]
lemma twoNo : d.ρ 0 ∈ d.sTwo := by simp [sTwo]
lemma threeNo : d.ρ 0 ∈ d.sThree := by simp [sThree]
lemma eyeCard : d.eyes.card = 3 := by simp [eyes,d.name]
lemma spokeCard : d.spokes.card = 3 := by
  have a : d.sOne ≠ d.sTwo := fun h => by
    have ha : d.ρ 1 ∈ d.sTwo := h ▸ show _ ∈ d.sOne by simp [sOne]
    simp [sTwo,d.name] at ha
  have b : d.sOne ≠ d.sThree := fun h => by
    have ha : d.ρ 1 ∈ d.sThree := h ▸ show _ ∈ d.sOne by simp [sOne]
    simp [sThree,d.name] at ha
  have c : d.sTwo ≠ d.sThree := fun h => by
    have ha : d.ρ 3 ∈ d.sThree := h ▸ show _ ∈ d.sTwo by simp [sTwo]
    simp [sThree,d.name] at ha
  simp [spokes,a,b,c]
lemma fanSpokes : d.spokes ⊆ fan d.E (d.ρ 0) := by
  simp only [spokes,Finset.insert_subset_iff,Finset.singleton_subset_iff]
  exact ⟨mem_fan.mpr ⟨d.oneIn,d.oneNo⟩,mem_fan.mpr ⟨d.twoIn,d.twoNo⟩,
    mem_fan.mpr ⟨d.threeIn,d.threeNo⟩⟩

lemma eyes_mem {p : Port α} (hp : p ∈ d.eyes) : p.1 ∈ d.spokes ∧ p.2 ∈ d.Z ∧ p.2 ∈ p.1 := by
  simp only [eyes,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl <;> simp [spokes,d.mark,sOne,sTwo,sThree]

end Quay

namespace Ashore
variable {d : Quay α} (h : Ashore d x P D)
include h

lemma starDark (he : e ∈ rejected d.E P) (hu : u ∈ d.Z) (hu' : u ∈ e) :
    u ∉ verts (layout d.Q D) := by
  intro hn
  obtain ⟨I,hi,huI⟩ := mem_verts.mp hn
  have hs := (chosen_scored hi).1.high huI
  have hne := (Finset.mem_sdiff.mp (rejected_at h.picked he)).2
  have hh : insert e (insert d.Z (fan (D ∩ d.Q) u)) ⊆ fan d.E u := by
    refine Finset.insert_subset (mem_fan.mpr ⟨(Finset.mem_sdiff.mp he).1,hu'⟩)
      (Finset.insert_subset (mem_fan.mpr ⟨d.ctx.toGlow.mark,hu⟩) ?_)
    intro g hg
    exact mem_fan.mpr ⟨h.sub (Finset.mem_inter.mp (mem_fan.mp hg).1).1,(mem_fan.mp hg).2⟩
  have h₁ : d.Z ∉ fan (D ∩ d.Q) u :=
    fun hg => d.ctx.red (Finset.mem_inter.mp (mem_fan.mp hg).1).2
  have h₂ : e ∉ insert d.Z (fan (D ∩ d.Q) u) := by
    intro hg
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact hne h.mark
    exact hne (Finset.mem_inter.mp (mem_fan.mp hg).1).1
  have ht := Finset.card_le_card hh
  rw [Finset.card_insert_of_notMem h₂,Finset.card_insert_of_notMem h₁,fan,fan,
    inc_singleton,inc_singleton,(d.ctx.cubic hu).1] at ht
  omega

end Ashore

namespace Ashore
variable {d : Quay α} (h : Ashore d (d.ρ 0) P D)
include h

lemma eyesIn : d.eyes ⊆ ports d.E D \ compressed d.E d.Q D := by
  intro p hp
  obtain ⟨hg,hu,hv⟩ := d.eyes_mem hp
  have ht := mem_fan.mp (d.fanSpokes hg)
  have hr := h.forbid ht.1 ht.2
  refine Finset.mem_sdiff.mpr ⟨mem_ports.mpr ⟨rejected_at h.picked hr,
    subset_verts h.mark hu,hv⟩,?_⟩
  exact fun hk => h.starDark hr hu hv (mem_pos.mp hk).2.1

lemma eyesPrice : (compressed d.E d.Q D).card + 3 ≤ (ports d.E D).card := by
  have hh := Finset.card_le_card h.eyesIn
  rw [d.eyeCard] at hh
  have := Finset.card_sdiff_add_card_eq_card (compact_subset d.E d.Q D)
  omega

lemma centreBound (hn : 4 ≤ (ports d.E D).card) :
    (rejected d.E P).card = 4 ∧ rejected d.E P ⊆ d.Q ∨
    ((rejected d.E P).card = 5 ∧ Saturated d.E P ∧ pot d.Q D = 2 ∧
      L d.Q D = 0 ∧ PairCompatible D ∧ seats d.E D = 2 ∧ (ports d.E D).card ≤ 5) := by
  have hr := h.strict h.positive
  have hs := h.slack h.picked
  have hp := h.eyesPrice
  have hl := (h.block_price h.picked).1
  obtain ⟨ha,hb⟩ := h.seat_bounds h.picked
  have hm := h.limits.1
  have hw : 2 ≤ drag d.Q d.E D := by
    rcases (h.good _ h.picked).bound with hx|⟨hk,_,hc⟩
    · unfold drag excess at *;omega
    have hh : seats d.E D = 2 := seats_two (fun _ hp _ hq _ =>
      hc _ (mem_ports.mp hp).2.1 _ (mem_ports.mp hq).2.1)
    unfold drag;omega
  by_cases h4 : (rejected d.E P).card = 4
  · exact .inl ⟨h4,h.clean h.picked hw⟩
  have hsat : Saturated d.E P := by unfold Saturated;omega
  unfold drag at hs hw
  have h5 : (rejected d.E P).card = 5 := by omega
  rcases (h.good _ h.picked).bound with hx|⟨hk,h0,hc⟩
  · have h1 : seats d.E D = 1 := by unfold excess at hx;omega
    have he : excess d.Q D = 2 := by unfold excess at *;omega
    have hpos : 0 < L d.Q D := by unfold excess at *;omega
    obtain ⟨I,hi⟩ := Finset.card_pos.mp (show 0 < (layout d.Q D).card from by
      by_contra! hl
      have h0 : L d.Q D = 0 := by
        rw [L,score,show layout d.Q D = ∅ from Finset.card_eq_zero.mp (by omega)]
        simp
      omega)
    have hd := h.no_intact hsat h.picked h1 (by omega) hi
    have ht := ((h.good _ h.picked).tight he hpos).intact I (chosen_scored hi)
    have := hd.2
    have := ht.2
    omega
  have hh : seats d.E D = 2 := seats_two (fun _ hp _ hq _ =>
    hc _ (mem_ports.mp hp).2.1 _ (mem_ports.mp hq).2.1)
  exact .inr ⟨h5,hsat,hk,h0,hc,hh,by omega⟩

end Ashore
end Liu757

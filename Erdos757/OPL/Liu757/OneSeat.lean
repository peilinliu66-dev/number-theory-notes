module

public import OPL.Liu757.Panel

@[expose] public section

/-!
# One-slot pieces and saturation
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


namespace Panel

variable (h : Panel O E P)
include h


lemma seat_bounds (hb : B ∈ P) : 1 ≤ seats E B ∧ seats E B ≤ 2 :=
  ⟨(seats_spec (h.pack.piece _ hb) E).1,(seats_spec (h.pack.piece _ hb) E).2.1⟩

lemma i (hb : B ∈ P) : seats E B < (ports E B).card :=
  cap_lt_ports (h.inside B hb) h.sharp.piece (h.pack.piece _ hb) (h.cap hb)

lemma price (hb : B ∈ P) :
    6 * pot O B ≤ 2 * ((ports E B).card : ℤ) + 3 * seats E B :=
  h.sharp.thirds (h.inside B hb) (h.pack.piece _ hb) (h.good B hb)

lemma block_price (hb : B ∈ P) :
    3 * L O B ≤ 2 * (compressed E O B).card ∧
      (compressed E O B).card ≤ (ports E B).card :=
  ⟨h.sharp.compressed_pay (h.inside B hb).1,Finset.card_le_card (compact_subset E O B)⟩

lemma two_or_small (hb : B ∈ P) (h1 : seats E B = 1) :
    excess O B ≤ 2 := by
  rcases (h.good B hb).bound with he|⟨_,_,hp⟩
  · exact he
  have := seats_two (E:=E) (B:=B) (fun _ h₁ _ h₂ _ =>
    hp _ (mem_ports.mp h₁).2.1 _ (mem_ports.mp h₂).2.1)
  omega

lemma strong_has_two (hb : B ∈ P) (h1 : seats E B = 1) (hk : 2 ≤ pot O B)
    (hl : excess O B = 2) : (compressed E O B).card + 2 ≤ (ports E B).card := by
  by_contra! hh
  have hh' := Sharp.minor_ports (E:=E) (h.good B hb) hl
    (by unfold excess at hl;omega) (by omega)
  have := seats_two hh'
  omega

lemma five (hb : B ∈ P) (h1 : seats E B = 1) (hk : 2 ≤ pot O B) :
    5 ≤ (ports E B).card := by
  obtain ⟨hc,hh⟩ := h.block_price hb
  have he := h.two_or_small hb h1
  by_cases hs : excess O B = 2
  · have := h.strong_has_two hb h1 hk hs
    unfold excess at *
    omega
  unfold excess at *
  omega

lemma port_row (hb : B ∈ P) {p : Port α} (hp : p ∈ ports E B) :
    p.1 ∈ rejected E P := by
  rw [h.pack.ports_eq hb] at hp
  exact (mem_pos.mp hp).1

lemma find_port (hb : B ∈ P) (he : e ∈ rejected E P)
    (hu : ¬Disjoint e (verts B)) : ∃ p ∈ ports E B, p.1 = e :=
  port_at (rejected_at hb he) hu

lemma present (hb : B ∈ P) (hi : I ∈ layout O B) :
    ∃ p ∈ ports E B, p.2 ∈ I := by
  have hh := h.sharp.third_head (h.inside _ hb).1 hi
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (pos (E \ B) I).card by omega)
  exact ⟨p,pos_mono (Finset.Subset.refl _) (chosen_scored hi).1.sub hp,(mem_pos.mp hp).2.1⟩

lemma antagonist (hs : Saturated E P) (hb : B ∈ P) (h1 : seats E B = 1)
    {p : Port α} (hp : p ∈ ports E B) :
    ∃ q ∈ ports E B, p.1 ≠ q.1 ∧ ∀ r ∈ ports E B, r.1 = p.1 →
      ¬ Compatible B r.2 q.2 := by
  have ht : ¬Disjoint p.1 (verts B) :=
    Finset.not_disjoint_iff.mpr ⟨p.2,(mem_ports.mp hp).2.2,(mem_ports.mp hp).2.1⟩
  obtain ⟨F,hpF,hF⟩ := h.refusal hs hb (h.port_row hb hp) ht
  have hc := hF.full
  rw [h1] at hc
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp (show (F.erase p.1).card = 1 by
    have := Finset.card_erase_add_one hpF;omega)
  have hg' : g ∈ F.erase p.1 := by simp [hg]
  obtain ⟨hne,hgF⟩ := Finset.mem_erase.mp hg'
  obtain ⟨q,hq,rfl⟩ := h.find_port hb (hF.sub hgF) (hF.touch _ hgF)
  refine ⟨q,hq,hne.symm,?_⟩
  intro r hr he
  rintro ⟨T,hT,hTr,hTq⟩
  apply hF.fail
  have hh := Finset.insert_erase hpF
  rw [hg] at hh
  rw [←hh,can_both]
  exact ⟨T,hT,⟨r.2,Finset.mem_inter.mpr ⟨he ▸ (mem_ports.mp hr).2.2,hTr⟩⟩,
    q.2,Finset.mem_inter.mpr ⟨(mem_ports.mp hq).2.2,hTq⟩⟩

lemma no_intact (hs : Saturated E P) (hb : B ∈ P) (h1 : seats E B = 1)
    (he : 0 ≤ excess O B) (hi : I ∈ layout O B) : Defect O B I := by
  rcases (chosen_scored hi).cases with ha|ha
  · obtain ⟨p,hp,hx⟩ := h.present hb hi
    obtain ⟨q,hq,_,hban⟩ := h.antagonist hs hb h1 hp
    exfalso
    exact hban _ hp rfl (((h.good B hb).two he).intact _ ha _ hx _
      (mem_ports.mp hq).2.1)
  exact ha

lemma all_defective (hs : Saturated E P) (hb : B ∈ P) (h1 : seats E B = 1)
    (hk : 2 ≤ pot O B) (hp : (ports E B).card ≤ 6) :
    0 ≤ excess O B ∧
    (compressed E O B) = ports E B ∧
    6 ≤ (ports E B).card ∧
    ∀ I ∈ layout O B, Defect O B I ∧ (pos (E \ B) I).card = 2 := by
  obtain ⟨hl,hc⟩ := h.block_price hb
  have ht := h.two_or_small hb h1
  have he : 0 ≤ excess O B := by unfold excess;omega
  have hd := fun I hI => h.no_intact hs hb h1 he (I:=I) hI
  have hz : excess O B ≤ 1 := by
    by_contra! hhh
    have h' : excess O B = 2 := by omega
    have ho : 0 < L O B := by unfold excess at *;omega
    obtain ⟨I,hi⟩ := Finset.card_pos.mp (show 0 < (layout O B).card by
      by_contra! hh
      have hj := Finset.card_eq_zero.mp (by omega : (layout O B).card = 0)
      simp [L,score,hj] at ho)
    have := ((h.good B hb).tight h' ho |>.intact _ (chosen_scored hi)).2
    have := (hd _ hi).2
    omega
  have hs' : L O B = (layout O B).card := by
    have h' := Finset.sum_const_nat (s:=layout O B) (f:=credit B)
      (fun I hi => (hd _ hi).2)
    simpa [L,score] using h'
  have := h.sharp.compact (h.inside _ hb).1
  have hr : 3 ≤ L O B := by unfold excess at hz;omega
  refine ⟨he,Finset.eq_of_subset_of_card_le (compact_subset ..) (by omega),by omega,?_⟩
  intro I hi
  have hsum : ∑ J ∈ layout O B, (pos (E \ B) J).card = (compressed E O B).card :=
    pos_sum (chosen O B).1.disj _
  have heq := Finset.sum_eq_sum_iff_of_le (s:=layout O B)
    (f:=fun _ => 2) (g:=fun J => (pos (E \ B) J).card) (fun J hj => by
      have := h.sharp.third_head (h.inside _ hb).1 hj
      rwa [(hd J hj).2] at this)
  exact ⟨hd I hi,(heq.mp (by rw [Finset.sum_const,smul_eq_mul,hsum];omega) I hi).symm⟩

end Panel

end Liu757

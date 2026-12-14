module

public import OPL.Liu757.Transfer

@[expose] public section

/-!
# Prescriptions pay for contact losses
The local capacity lemma in Peilin Liu, §2.  No Hall conclusion is
assumed during the inductive definition: the strict lower bound on
the number of exterior contacts was proved for arbitrary pieces.
-/
namespace Liu757

open OpenProblemsLab.HY

abbrev Port (α : Type*) := Finset α × α

variable {α : Type*} [DecidableEq α] {O E B A : Family α}
  {I J K : Finset α} {p q r : Port α} {n : ℕ}

lemma mem_ports : p ∈ ports E B ↔ p.1 ∈ E \ B ∧ p.2 ∈ verts B ∧ p.2 ∈ p.1 := mem_pos

lemma mem_pos_of_port (hp : p ∈ ports E B) (hx : p.2 ∈ I) : p ∈ pos (E \ B) I :=
  mem_pos.mpr ⟨(mem_ports.mp hp).1,hx,(mem_ports.mp hp).2.2⟩

lemma port_at {e : Finset α} (he : e ∈ E \ B) (hc : ¬ Disjoint e (verts B)) :
    ∃ p ∈ ports E B, (p : Port α).1 = e := by
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp hc
  exact ⟨(e,x),mem_ports.mpr ⟨he,hx',hx⟩,rfl⟩

lemma cap_lt_ports (hs : B ⊂ E) (hd : Piece E) (hb : Piece B) (hc : Capacity E B n) :
    n < (ports E B).card := by
  have hs' : Inside E {B} := by simpa [Inside]
  have hk := hb.singleton.strict (c := fun _ => n) hs' hd (Finset.singleton_nonempty B)
    (by simpa)
  simp only [Finset.sum_singleton,links,total_singleton] at hk
  exact hk.trans_le (inc_le_pos ..)

def TwoPorts (E B : Family α) : Prop :=
  ∀ p ∈ ports E B, ∀ q ∈ ports E B, p ≠ q → Compatible B p.2 q.2

def ThreePorts (E B : Family α) : Prop :=
  ∀ p ∈ ports E B, ∀ q ∈ ports E B, ∀ r ∈ ports E B,
    p ≠ q → p ≠ r → q ≠ r → Ask B {p.2,q.2,r.2}

theorem TwoPorts.cap (h : TwoPorts E B) (hb : Piece B) : Capacity E B 2 := by
  intro D hs hc hk
  by_cases h₁ : D.card ≤ 1
  · exact hb.one E D hs hc h₁
  obtain ⟨e,f,hef,rfl⟩ := Finset.card_eq_two.mp (show D.card = 2 by omega)
  obtain ⟨p,hp,rfl⟩ := port_at (hs (show e ∈ ({e,f} : Family α) by simp)) (hc _ (by simp))
  obtain ⟨q,hq,rfl⟩ := port_at (hs (show f ∈ ({p.1,f} : Family α) by simp)) (hc _ (by simp))
  obtain ⟨T,ht,hpt,hqt⟩ := h p hp q hq (fun heq => hef (congrArg Prod.fst heq))
  refine ⟨T,ht,?_⟩
  intro g hg
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl|rfl
  · exact ⟨p.2,Finset.mem_inter.mpr ⟨(mem_ports.mp hp).2.2,hpt⟩⟩
  · exact ⟨q.2,Finset.mem_inter.mpr ⟨(mem_ports.mp hq).2.2,hqt⟩⟩

theorem ThreePorts.cap (h : ThreePorts E B) (htwo : TwoPorts E B) (hb : Piece B) :
    Capacity E B 3 := by
  intro D hs hc hk
  by_cases h₂ : D.card ≤ 2
  · exact htwo.cap hb D hs hc h₂
  obtain ⟨e,f,g,hef,heg,hfg,rfl⟩ := Finset.card_eq_three.mp (show D.card = 3 by omega)
  obtain ⟨p,hp,rfl⟩ := port_at (hs (show e ∈ ({e,f,g} : Family α) by simp)) (hc _ (by simp))
  obtain ⟨q,hq,rfl⟩ := port_at (hs (show f ∈ ({p.1,f,g} : Family α) by simp)) (hc _ (by simp))
  obtain ⟨r,hr,rfl⟩ := port_at (hs (show g ∈ ({p.1,q.1,g} : Family α) by simp)) (hc _ (by simp))
  obtain ⟨T,ht,hsub⟩ := h p hp q hq r hr (fun heq => hef (congrArg Prod.fst heq))
    (fun heq => heg (congrArg Prod.fst heq)) (fun heq => hfg (congrArg Prod.fst heq))
  refine ⟨T,ht,?_⟩
  intro e he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact ⟨p.2,Finset.mem_inter.mpr ⟨(mem_ports.mp hp).2.2,hsub (by simp)⟩⟩
  · exact ⟨q.2,Finset.mem_inter.mpr ⟨(mem_ports.mp hq).2.2,hsub (by simp)⟩⟩
  · exact ⟨r.2,Finset.mem_inter.mpr ⟨(mem_ports.mp hr).2.2,hsub (by simp)⟩⟩

theorem Good.two_full (hg : Good O B) (hs : B ⊆ E) (hz : idle O E B = 0)
    (he : 0 ≤ excess O B) : TwoPorts E B := by
  intro p hp q hq hne
  obtain ⟨I,hi,hx⟩ := idle_inside hs hz hp
  obtain ⟨J,hj,hy⟩ := idle_inside hs hz hq
  have h := hg.two he
  rcases (chosen_scored hi).cases with ha|ha
  · exact h.intact _ ha _ hx _ (mem_ports.mp hq).2.1
  rcases (chosen_scored hj).cases with hb|hb
  · exact (h.intact _ hb _ hy _ (mem_ports.mp hp).2.1).symm
  have hij : I ≠ J := by
    rintro rfl
    have hk := idle_local hs hi
    rw [hz,ha.2,Nat.add_zero] at hk
    exact hne (Finset.card_le_one_iff.mp hk (mem_pos_of_port hp hx)
      (mem_pos_of_port hq hy))
  exact h.defective _ _ ha hb ((chosen O B).1.disj hi hj hij) _ hx _ hy

theorem Good.two_one (hg : Good O B) (hs : B ⊂ E) (hd : Piece E) (hb : Piece B)
    (hz : idle O E B ≤ 1) (he : excess O B = 2) : TwoPorts E B := by
  have hp := cap_lt_ports hs hd hb (hb.one E)
  have hk := idle_account hs.1 O
  have hr := hg.tight he (by omega)
  have hw := hg.two (by omega)
  intro p hp q hq hne
  rcases idle_either hs.1 hz hp hq hne with ⟨I,hi,hx⟩|⟨I,hi,hx⟩
  · exact hw.intact _ (hr.intact _ (chosen_scored hi)) _ hx _ (mem_ports.mp hq).2.1
  · exact (hw.intact _ (hr.intact _ (chosen_scored hi)) _ hx _ (mem_ports.mp hp).2.1).symm

theorem Good.three_full (hg : Good O B) (hs : B ⊆ E) (hz : idle O E B = 0)
    (he : excess O B = 2) : ThreePorts E B := by
  intro p hp q hq r hr hpq hpr hqr
  obtain ⟨I,hi,hx⟩ := idle_inside hs hz hp
  obtain ⟨J,hj,hy⟩ := idle_inside hs hz hq
  obtain ⟨K,hk,hz'⟩ := idle_inside hs hz hr
  have h := hg.three (by omega)
  have ht := hg.tight he (chosen_scored hi).live
  have ii := ht.intact _ (chosen_scored hi)
  have ij := ht.intact _ (chosen_scored hj)
  have ik := ht.intact _ (chosen_scored hk)
  have hd := (chosen O B).1.disj
  by_cases hij : I = J
  · subst J
    have hik : I ≠ K := by
      rintro rfl
      have hk' := idle_local hs hi
      have hl : ({p,q,r} : Finset (Port α)) ⊆ pos (E \ B) I := by
        simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
        exact ⟨mem_pos_of_port hp hx,mem_pos_of_port hq hy,mem_pos_of_port hr hz'⟩
      have ha := Finset.card_le_card hl
      rw [Finset.card_eq_three.mpr ⟨p,q,r,hpq,hpr,hqr,rfl⟩] at ha
      rw [hz,ii.2] at hk'
      omega
    exact h.double _ _ ii ik (hd hi hk hik) _ hx _ hy _ hz'
  by_cases hik : I = K
  · subst K
    apply (h.double _ _ ii ij (hd hi hj hij) _ hx _ hz' _ hy).mono
    simp [Finset.insert_subset_iff]
  by_cases hjk : J = K
  · subst K
    apply (h.double _ _ ij ii (hd hj hi (Ne.symm hij)) _ hy _ hz' _ hx).mono
    simp [Finset.insert_subset_iff]
  exact h.single _ _ _ ii.scored ij.scored ik.scored (hd hi hj hij) (hd hi hk hik)
    (hd hj hk hjk) _ hx _ hy _ hz'

/-- Liu's capacity lemma, including the exceptional value four. -/
theorem Good.capacity (hg : Good O B) (hs : B ⊂ E) (hd : Piece E) (hb : Piece B) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ 3 ∧ Capacity E B c ∧
      excess O B + 1 ≤ (c : ℤ) + idle O E B := by
  have h₁ := hb.one E
  rcases hg.bound with hh|⟨hp,hl,hpair⟩
  · by_cases lo : excess O B ≤ (idle O E B : ℤ)
    · exact ⟨1,by decide,by decide,h₁,by omega⟩
    by_cases hi : excess O B = 2
    · have ht := hg.two_one hs hd hb (by omega) hi
      by_cases hu : idle O E B = 0
      · exact ⟨3,by decide,by decide,(hg.three_full hs.1 hu hi).cap ht hb,by omega⟩
      exact ⟨2,by decide,by decide,ht.cap hb,by omega⟩
    exact ⟨2,by decide,by decide,
      (hg.two_full hs.1 (by omega) (by omega)).cap hb,by omega⟩
  · have h₂ := hb.two hpair E
    have hk := cap_lt_ports hs hd hb h₂
    have ha := idle_account hs.1 O
    refine ⟨2,by decide,by decide,h₂,?_⟩
    unfold excess
    omega

end Liu757

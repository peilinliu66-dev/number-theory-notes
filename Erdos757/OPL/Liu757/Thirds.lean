module

public import OPL.Liu757.Strict

@[expose] public section

/-!
# The sharper restoration account: three ports for each intact block
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


open scoped Classical in
noncomputable def seats (E B : Family α) : ℕ := if TwoPorts E B then 2 else 1

lemma seats_spec (hb : Piece B) (E : Family α) :
    1 ≤ seats E B ∧ seats E B ≤ 2 ∧ Capacity E B (seats E B) := by
  unfold seats
  split
  · exact ⟨by decide,le_rfl,TwoPorts.cap (by assumption) hb⟩
  exact ⟨le_rfl,by decide,hb.one E⟩

lemma seats_two (h : TwoPorts E B) : seats E B = 2 := by simp [seats,h]

lemma seats_iff : seats E B = 2 ↔ TwoPorts E B := by
  classical
  by_cases h : TwoPorts E B <;> simp [seats,h]

noncomputable def compressed (E O B : Family α) := pos (E \ B) (verts (layout O B))

lemma compact_subset (E O B : Family α) : compressed E O B ⊆ ports E B :=
  pos_mono (Finset.Subset.refl _) (chosen O B).1.sub

structure Sharp (O E : Family α) : Prop where
  piece : Piece E
  strict : ∀ {I}, Fits O E I → 19 ≤ (pos E I).card

lemma Failure.sharp (h : Failure O E) : Sharp O E := ⟨h.piece,fun {_} hi => h.strict hi⟩

namespace Sharp

variable (h : Sharp O E)
include h

lemma third_head (hs : B ⊆ E) (hi : I ∈ layout O B) :
    credit B I + 1 ≤ (pos (E \ B) I).card := by
  have he := h.strict ((chosen_scored hi).1.mono
    (Finset.inter_subset_inter hs (Finset.Subset.refl O)))
  have hk := (chosen_scored hi).2
  have := pos_diff hs I
  unfold credit at *
  omega

lemma compact (hs : B ⊆ E) :
    L O B + (layout O B).card ≤ (compressed E O B).card := by
  have hp : ∑ I ∈ layout O B, (pos (E \ B) I).card = (compressed E O B).card :=
    pos_sum (chosen O B).1.disj _
  have hl := Finset.sum_le_sum (s:=layout O B) (fun _ hi => h.third_head hs hi)
  rw [hp,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at hl
  exact hl

lemma compressed_pay (hs : B ⊆ E) :
    3 * L O B ≤ 2 * (compressed E O B).card := by
  have hh := Finset.sum_le_sum (s:=layout O B)
    (fun _ hi => (chosen_scored hi).1.max_credit)
  rw [Finset.sum_const,smul_eq_mul] at hh
  change L O B ≤ _ at hh
  have := h.compact hs
  omega

omit h in
lemma minor_ports (hg : Good O B) (he : excess O B = 2)
    (hl : 0 < L O B) (hp : (ports E B).card ≤ (compressed E O B).card + 1) :
    TwoPorts E B := by
  have ht := hg.tight he hl
  have ht' := hg.two (by omega)
  have hh := Finset.card_sdiff_add_card_eq_card (compact_subset E O B)
  intro p hp' q hq hne
  by_cases hh' : p ∈ compressed E O B
  · obtain ⟨I,hi,hx⟩ := mem_verts.mp (mem_pos.mp hh').2.1
    exact ht'.intact _ (ht.intact _ (chosen_scored hi)) _ hx _ (mem_ports.mp hq).2.1
  by_cases hh'' : q ∈ compressed E O B
  · obtain ⟨I,hi,hx⟩ := mem_verts.mp (mem_pos.mp hh'').2.1
    exact (ht'.intact _ (ht.intact _ (chosen_scored hi)) _ hx _ (mem_ports.mp hp').2.1).symm
  exact (Finset.one_lt_card.mpr ⟨p,Finset.mem_sdiff.mpr ⟨hp',hh'⟩,q,
    Finset.mem_sdiff.mpr ⟨hq,hh''⟩,hne⟩).not_ge (by omega) |>.elim

lemma thirds (hs : B ⊂ E) (hb : Piece B) (hg : Good O B) :
    6 * pot O B ≤ 2 * ((ports E B).card : ℤ) + 3 * seats E B := by
  obtain ⟨h1,h2,hcap⟩ := seats_spec hb E
  have hk := cap_lt_ports hs h.piece hb hcap
  have hp := h.compressed_pay hs.1
  have hc := Finset.card_le_card (compact_subset E O B)
  rcases hg.bound with he|⟨he,_,hpc⟩
  · by_cases he' : excess O B = 2
    · by_cases hl : 0 < L O B
      · by_cases hd : (ports E B).card ≤ (compressed E O B).card + 1
        · have := seats_two (minor_ports hg he' hl hd)
          unfold excess at he'
          omega
        unfold excess at he'
        omega
      unfold excess at he'
      omega
    unfold excess at *
    omega
  have hm : TwoPorts E B := fun _ hp _ hq _ =>
    hpc _ (mem_ports.mp hp).2.1 _ (mem_ports.mp hq).2.1
  have := seats_two hm
  omega

lemma thirds_tight (hs : B ⊂ E) (hb : Piece B) (hg : Good O B)
    (he : 6 * pot O B = 2 * ((ports E B).card : ℤ) + 3 * seats E B) :
    TwoPorts E B ∧ ((ports E B).card : ℤ) = 3 * (pot O B - 1) ∧
     ((pot O B = 2 ∧ L O B = 0 ∧ PairCompatible B) ∨
      (excess O B = 2 ∧ 0 < L O B ∧ compressed E O B = ports E B ∧
       ∀ I ∈ layout O B, Intact O B I ∧ (pos (E \ B) I).card = 3)) := by
  obtain ⟨h1,h2,hcap⟩ := seats_spec hb E
  have hk := cap_lt_ports hs h.piece hb hcap
  have hp := h.compressed_pay hs.1
  have hc := Finset.card_le_card (compact_subset E O B)
  refine ⟨seats_iff.mp (by omega),by omega,?_⟩
  rcases hg.bound with hle|hh
  · right
    have he' : excess O B = 2 := by unfold excess at *;omega
    have hl : 0 < L O B := by unfold excess at *;omega
    refine ⟨he',hl,Finset.eq_of_subset_of_card_le (compact_subset ..)
      (by unfold excess at *;omega),?_⟩
    intro I hi
    have hr := hg.tight he' hl
    have ha := hr.intact _ (chosen_scored hi)
    refine ⟨ha,?_⟩
    have hsum : ∑ J ∈ layout O B, (pos (E \ B) J).card = (compressed E O B).card :=
      pos_sum (chosen O B).1.disj _
    have heq : L O B = (layout O B).card * 2 := by
      unfold L score
      exact Finset.sum_const_nat (fun J hj => (hr.intact J (chosen_scored hj)).2)
    have heq' := Finset.sum_eq_sum_iff_of_le (s:=layout O B)
      (f:=fun _ => 3) (g:=fun J => (pos (E \ B) J).card) (fun J hj => by
        have := h.third_head hs.1 hj
        rwa [(hr.intact J (chosen_scored hj)).2] at this)
    exact (heq'.mp (by rw [Finset.sum_const,smul_eq_mul,hsum];unfold excess at *;omega)
      I hi).symm
  exact .inl hh

end Sharp

end Liu757

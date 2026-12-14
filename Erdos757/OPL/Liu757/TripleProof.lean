module

public import OPL.Liu757.Heavy

@[expose] public section

/-!
# Three simultaneous prescriptions
This closes the three-block part of Proposition 4 for a minimal
counterexample using the exact flow accounting on the switches.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a : Frame α} {u v i : α} {c : Finset α → Switch α} {p : Finset α → α}


lemma Harvest.single_budget (h : Harvest E A c N D) (hc : Circuit O E A c p)
    (hp : Challenge O E) (ht : A.card = 3) (hn : Conflict (del E (verts A)) N)
    (ha : Amend O E Q (del E (verts A) ∪ N) (verts A))
    (hr : Reduces (del E (verts A) ∪ N) P) :
    SingleBudget E Q N (verts A) P (roots E A c).card (deficit E A c D) := by
  intro B hb hs hl
  have hm := (mem_foreign.mp hb).1
  have hb' := (sub_total hm).trans hr.sub
  have hpiece := hr.piece _ hm
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0 < (B ∩ N).card by omega)
  obtain ⟨hf,hf'⟩ := Finset.mem_inter.mp hf
  obtain ⟨e,he,rfl⟩ := h.hit hf'
  have hk : 1 < (bud E A c e).card := by
    have hh := Finset.card_pos.mpr (hc.grow (h.sub he))
    by_contra! hv
    exact hl.not_ge (h.simple_res hc hp ht ha hb' hpiece hs he hf (by omega))
  have hm₂ := hc.funded (h.sub he) hk
  refine ⟨by omega,?_,?_⟩
  · rw [h.one_loss hc hp.piece ht he hk]
    exact h.extra_res hc hp hn ha hb' hpiece he hf hl
  intro C heC hne hs'
  have hx := (mem_foreign.mp heC).1
  obtain ⟨g,hg⟩ := Finset.card_pos.mp (show 0 < (C ∩ N).card by omega)
  obtain ⟨hg,hg'⟩ := Finset.mem_inter.mp hg
  obtain ⟨f,hf',rfl⟩ := h.hit hg'
  have hne' : f ≠ e := fun heq => Finset.disjoint_left.mp (hr.edges hx hm hne) hg (heq ▸ hf)
  exact h.simple_res hc hp ht ha ((sub_total hx).trans hr.sub) (hr.piece _ hx) hs'
    hf' hg (hc.cheaper ht (h.sub he) hk (h.sub hf') hne')

lemma Circuit.requested (hc : Circuit O E A c p) (hp : Challenge O E)
    (hex : 1 ≤ excess O E) (ht : A.card = 3) :
    Can (del E (verts A)) (requests E A c) := by
  by_contra hn
  obtain ⟨N,hN,hN'⟩ := conflict_of_failure hn
  obtain ⟨D,hD⟩ := harvest_exists hN
  obtain ⟨Q,ha⟩ := hD.replace hc hp ht hN'
  obtain ⟨P,hr⟩ := ha.admiss.clean.reduce
  have hne := Finset.card_pos.mpr (hN'.nonempty (hp.piece.clean.mono (del_subset E _)))
  have hk := hc.root_size
  have hh := hD.shortage hc hp.piece
  have hnum := hD.card
  have hm := hD.off_price hc hp.piece hr.toPacking (hN'.new_eq ha.admiss.clean hr)
  exact ha.triple_price hp hex hc.flock ht hN' hr (k:=(roots E A c).card)
    (d:=deficit E A c D) (by omega) hnum (by omega) (by omega)
    (hD.support hc) (hD.toll_price hc hp.admiss Q) (by omega)
    (hD.single_budget hc hp ht hN' ha hr)

lemma Challenge.ask_three (h : Challenge O E) (hex : 1 ≤ excess O E)
    (ha : Flock O E A) (ht : A.card = 3) (hp : ∀ I ∈ A, p I ∈ I) : Ask E (A.image p) := by
  have hn := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨c,hc⟩ := ha.circuit hn hp
  obtain ⟨T,hT,hs⟩ := hc.requested h hex ht
  exact (hc.pay hs).finish hT (h.drop ha hn (by omega) (by omega))

theorem Challenge.prescribe_three (h : Challenge O E) (hex : 1 ≤ excess O E) :
    ThreeRequests O E := by
  constructor
  · intro I J K hi hj hk hij hik hjk x hx y hy z hz
    let p := fun L : Finset α => if L = I then x else if L = J then y else z
    have hA : Flock O E {I,J,K} := hi.insert (hj.pair hk hjk)
      (by simpa [verts] using Finset.disjoint_union_right.mpr ⟨hij,hik⟩)
    have h₁ := hi.ne hij
    have h₂ := hi.ne hik
    have h₃ := hj.ne hjk
    have hI : p I = x := by simp [p]
    have hJ : p J = y := by simp [p,h₁.symm]
    have hK : p K = z := by simp [p,h₂.symm,h₃.symm]
    have hnum : ({I,J,K} : Family α).card = 3 := by simp [h₁,h₂,h₃]
    have hh : ∀ L ∈ ({I,J,K} : Family α), p L ∈ L := by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro L (rfl|rfl|rfl)
      · rw [hI]; exact hx
      · rw [hJ]; exact hy
      · rw [hK]; exact hz
    simpa only [Finset.image_insert,Finset.image_singleton,hI,hJ,hK] using h.ask_three hex hA hnum hh
  intro I J ha hb hd x hx y hy z hz
  exact h.intact_double hex ha hb hd hx hy hz

end Liu757

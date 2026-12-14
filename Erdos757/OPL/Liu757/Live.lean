module

public import OPL.Liu757.KnotBill
public import OPL.Liu757.TripleProof

@[expose] public section

/-!
# Proposition 4 for every positive-score challenge (Peilin Liu, §§3–4)
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a b : Frame α} {u v i l : α}


namespace Peel

variable (h : Peel O E a B) {r₁ r₂ J₁ J₂ J₃ : Finset α}
include h


theorem clear : surplus E B a = ∅ := by
  have := h.few
  have := h.not_two
  by_contra hn
  have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hn)
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp (show (surplus E B a).card = 1 by omega)
  obtain ⟨b,i,l,hk⟩ := h.knot he
  exact hk.impossible

lemma precise : E \ B = a.rows := by
  have hs := Finset.sdiff_union_of_subset h.gone
  rw [←surplus,h.clear,Finset.empty_union] at hs
  exact hs.symm

lemma full : B = del E a.int := by
  apply Finset.Subset.antisymm h.sub
  intro e he
  by_contra hn
  have hh : e ∈ E \ B := Finset.mem_sdiff.mpr ⟨(mem_del.mp he).1,hn⟩
  rw [h.precise] at hh
  exact a.touch hh (mem_del.mp he).2

lemma pristine : Intact O E a.int := by
  refine ⟨h.frame.fits,?_⟩
  have hk := h.frame.extra_count h.live
  have he : E \ a.rows = B := by rw [←h.precise,Finset.sdiff_sdiff_eq_self h.proper.1]
  rw [he] at hk
  have hp : pos B a.int = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
    Finset.disjoint_left.mp h.disjoint
      (subset_verts (mem_pos.mp hp).1 (mem_pos.mp hp).2.2) (mem_pos.mp hp).2.1
  rw [hp,Finset.card_empty] at hk
  omega

lemma positive : 1 ≤ excess O B := by
  have hb := h.budget
  by_contra! hn
  have h₂ := h.good.two_full h.proper.1 (by omega) (by omega)
  obtain ⟨u,v,huv,hen⟩ := Finset.card_eq_two.mp a.two
  obtain ⟨r₁,_,hp⟩ := h.end_port (show u ∈ a.ext by simp [hen])
  obtain ⟨r₂,_,hq⟩ := h.end_port (show v ∈ a.ext by simp [hen])
  obtain ⟨T,ht,hu,hv⟩ := h₂ _ hp _ hq (fun h => huv (congrArg Prod.snd h))
  apply h.ban ht
  · rw [hen,Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨hu,hv⟩
  rw [h.clear]
  intro e he
  exact False.elim (Finset.notMem_empty _ he)

end Peel

variable {J₁ J₂ J₃ : Finset α}

lemma Challenge.exact_removal (h : Challenge O E) (ht : excess O E = 2) (hi : Scored O E I) :
    Intact O E I ∧ Piece (del E I) ∧ verts (del E I) = verts E \ I ∧
      1 ≤ excess O (del E I) := by
  obtain ⟨a,ha,rfl⟩ := hi.1.frame
  obtain ⟨B,hb⟩ := h.peel ht ha hi.2
  rw [←hb.full]
  exact ⟨hb.pristine,hb.piece,hb.ground,hb.positive⟩

lemma Intact.retain (hi : Intact O E I) (hj : Intact O E J₁) (hd : Disjoint I J₁) :
    Intact O (del E J₁) I := by
  obtain ⟨a,ha,rfl⟩ := hi.1.frame
  have hh := ha.ends_out hi.2 hj hd
  have hk : a.On O (del E J₁) := by
    intro e he
    exact Finset.mem_inter.mpr ⟨mem_del.mpr ⟨ha.sub he,
      Finset.disjoint_left.mpr (fun x hx hx' =>
        (Finset.mem_union.mp (Frame.labels he hx)).elim
          (fun hh => Finset.disjoint_left.mp hd hh hx')
          (fun he => Finset.disjoint_left.mp hh he hx'))⟩,
      (Finset.mem_inter.mp (ha he)).2⟩
  have hp := pos_diff (del_subset E J₁) a.int
  have hb := hk.fits.max_credit
  have hc := hi.2
  refine ⟨hk.fits,?_⟩
  unfold credit at *
  omega

lemma Challenge.together (h : Challenge O E) (ht : excess O E = 2)
    (hi : Scored O E I) (hx : x ∈ I)
    (hs : ThreeRequests O (del E I) → Intact O E I → Ask (del E I) U) :
    Ask E (insert x U) := by
  obtain ⟨hi',hp,_,hh⟩ := h.exact_removal ht hi
  obtain ⟨a,ha,rfl⟩ := hi.1.frame
  obtain ⟨T,hT,hu⟩ := hs ((h.sub ha.remainder hp).three hh) hi'
  apply ((hi'.one hx T).mono (Finset.Subset.refl _) _).finish hT (ha.drop hi.2 h.piece)
  exact Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    (hu.trans Finset.subset_union_right)

theorem Challenge.tight_rules (h : Challenge O E) (ht : excess O E = 2) : TightRules O E := by
  have hin : ∀ I, Scored O E I → Intact O E I := fun _ hi => (h.exact_removal ht hi).1
  refine ⟨hin,fun _ hi => (h.exact_removal ht hi).2,?_,?_,?_⟩
  · intro I J hi hj hd x hx y hy z hz
    exact h.intact_extra ht.ge (hin _ hi) (hin _ hj) hd hx hy hz
  · intro I J K U hi hj hk hu hij hik hiu hjk hju hku x hx y hy z hz w hw
    apply h.together ht hi hx
    intro h3 hi'
    exact h3.single _ _ _ ((hin _ hj).retain hi' hij.symm).scored
      ((hin _ hk).retain hi' hik.symm).scored ((hin _ hu).retain hi' hiu.symm).scored
      hjk hju hku _ hy _ hz _ hw
  intro I J K hi hj hk hij hik hjk x hx y hy z hz w hw
  have hq : Ask E {w,x,y,z} := by
    apply h.together ht hk hw
    intro h3 hk'
    exact h3.double _ _ ((hin _ hi).retain hk' hik) ((hin _ hj).retain hk' hjk)
      hij _ hx _ hy _ hz
  apply hq.mono
  simp [Finset.insert_subset_iff]

theorem Challenge.live_good (h : Challenge O E) (hl : 0 < L O E) : Good O E :=
  ⟨h.live_bound hl,h.prescribe_two,h.prescribe_three,fun ht _ => h.tight_rules ht⟩

end Liu757

module

public import OPL.Liu757.SplitCost

@[expose] public section

/-!
# A fresh triple across the arms; it cannot support a basis
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma Admiss.add_tip (h : Admiss O E) (hk : U.card = 3)
    (hl : ∀ i ∈ E ∩ O, (U ∩ i).card ≤ 1) (hu : v ∈ U) (hn : v ∉ verts E) :
    Admiss (insert U O) (insert U E) := by
  have hh : insert U E ∩ insert U O = insert U (E ∩ O) := by ext; simp;tauto
  have hi := h.ordinary.l3
  have hs : IsL3 (insert U (E ∩ O)) := by
    constructor
    · intro i hx
      exact (Finset.mem_insert.mp hx).elim (fun he => he.symm ▸ hk) (fun h => hi.card3 i h)
    intro i ha j hb ht
    rcases Finset.mem_insert.mp ha with rfl|ha' <;> rcases Finset.mem_insert.mp hb with rfl|hb'
    · contradiction
    · exact hl _ hb'
    · rw [Finset.inter_comm];exact hl _ ha'
    exact hi.linear _ ha' _ hb' ht
  refine ⟨?_,?_,hh.symm ▸ h.ordinary.new_leaf hs hu (fun hh => hn
    (verts_mono Finset.inter_subset_left hh))⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨_,hu⟩
    exact h.clean i hi
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact hk.le
  exact h.size i hi

lemma Frame.order_three (a : Frame α) (he : e ∈ a.rows) (hx : x ∈ e)
    (hl : deg a.rows x ≤ 1) : ∃ i ∈ e, 3 ≤ deg a.rows i := by
  have h3 : ∀ t : Fin 3, ∀ U ∈ Block.base t, ∀ i ∈ U, deg (Block.base t) i ≤ 1 →
      ∃ j ∈ U, 3 ≤ deg (Block.base t) j := by decide +kernel
  obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,hk⟩ := h3 a.t U hu i hi ((a.atBase i).trans hl)
  exact ⟨_,Finset.mem_image_of_mem _ hj,hk.trans (a.atBase j)⟩

def crown (E C : Family α) (f g : Finset α) := insert (endsC C) (paired E C f g)

namespace Branch
variable (h : Branch O E Q Z C v x y e f g)
include h


lemma no_v : v ∉ verts (paired E C f g) :=
  fun hi => not_del E v (verts_mono h.pair_in hi)

lemma extra : endsC C ∉ paired E C f g := fun hh => h.no_v (subset_verts hh h.ve)

lemma edgeOnly (hi : U ∈ paired E C f g) (hu : u ∈ U) (hc : u ∈ verts C) :
    (u = x ∧ U = f) ∨ (u = y ∧ U = g) := by
  rcases Finset.mem_union.mp hi with hh|hh
  · exact (Finset.disjoint_left.mp (mem_del.mp hh).2 hu hc).elim
  rcases Finset.mem_insert.mp hh with rfl|hi
  · exact .inl ⟨h.rot.only_e hu hc,rfl⟩
  rw [Finset.mem_singleton.mp hi] at hu
  exact .inr ⟨h.rot.rot.only_e hu hc,Finset.mem_singleton.mp hi⟩

lemma admissible : Admiss (insert (endsC C) O) (crown E C f g) := by
  apply ((h.guarded _ h.vc).mono h.pair_in).add_tip h.three _ h.ve h.no_v
  intro i hi
  apply Finset.card_le_one.mpr
  intro l hl j hj
  have hm := (Finset.mem_inter.mp hi).1
  rcases h.edgeOnly hm (Finset.mem_inter.mp hl).2 (endsC_sub (Finset.mem_inter.mp hl).1)
    with ⟨hl,hf⟩|⟨hl,hg⟩ <;>
   rcases h.edgeOnly hm (Finset.mem_inter.mp hj).2 (endsC_sub (Finset.mem_inter.mp hj).1)
    with ⟨hj,hf'⟩|⟨hj,hg'⟩
  · exact hl.trans hj.symm
  · exact (h.rot.ef (hf.symm.trans hg')).elim
  · exact (h.rot.ef (hf'.symm.trans hg)).elim
  · exact hl.trans hj.symm

lemma low_pair (hu : u ∈ verts C) : deg (paired E C f g) u ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro d hd i hi
  rcases h.edgeOnly (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2 hu
    with ⟨hl,hf⟩|⟨hl,hg⟩ <;>
   rcases h.edgeOnly (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2 hu
    with ⟨hj,hf'⟩|⟨hj,hg'⟩
  · exact hf.trans hf'.symm
  · exact (h.xy (hl.symm.trans hj)).elim
  · exact (h.xy (hj.symm.trans hl)).elim
  · exact hg.trans hg'.symm

lemma low_crown (hu : u ∈ verts C) : deg (crown E C f g) u ≤ 2 := by
  have hi : (crown E C f g).filter (fun d => u ∈ d) ⊆
      insert (endsC C) ((paired E C f g).filter (fun d => u ∈ d)) := by
    intro d hd
    obtain ⟨hd,he⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_insert.mpr ((Finset.mem_insert.mp hd).imp_right (fun h' =>
      Finset.mem_filter.mpr ⟨h',he⟩))
  exact (Finset.card_le_card hi).trans ((Finset.card_insert_le ..).trans
    (Nat.add_le_add_right (h.low_pair hu) 1))

lemma crownTip : Pendant (crown E C f g) (endsC C) v := by
  refine ⟨Finset.mem_insert_self ..,h.ve,fun {i} hi hv => ?_⟩
  exact (Finset.mem_insert.mp hi).resolve_right (fun hh => h.no_v (subset_verts hh hv))

lemma no_crown (ha : a.rows ⊆ crown E C f g) : endsC C ∉ a.rows := by
  intro hh
  have hv := pendant_iff.mp ⟨_,h.crownTip⟩
  obtain ⟨i,hi,hg⟩ := a.order_three hh h.ve ((deg_subset ha v).trans_eq hv)
  have := hg.trans ((deg_subset ha i).trans (h.low_crown (endsC_sub hi)))
  exact (by decide : ¬ 3 ≤ 2) this

lemma back_base (ha : a.rows ⊆ crown E C f g) : a.rows ⊆ paired E C f g := by
  intro i hi
  exact (Finset.mem_insert.mp (ha hi)).resolve_left (fun he => h.no_crown ha (he ▸ hi))

lemma aligned (hs : D ⊆ crown E C f g) (hi : Fits (insert (endsC C) O) D I) :
    Fits O E I ∧ Disjoint I (verts C) := by
  obtain ⟨a,ha,rfl⟩ := hi.frame
  have hb := ha.sub.trans hs
  have hq := h.back_base hb
  have hp : a.On O E := by
    intro i hi
    exact Finset.mem_inter.mpr ⟨h.pair_under.1 (hq hi),
      (Finset.mem_insert.mp (Finset.mem_inter.mp (ha hi)).2).resolve_left
        (fun he => h.no_crown hb (he ▸ hi))⟩
  refine ⟨hp.fits,Finset.disjoint_left.mpr ?_⟩
  intro i hi hc
  exact (by decide : ¬ 2 ≤ 1) ((a.high hi).trans ((deg_subset hq _).trans (h.low_pair hc)))

end Branch
end Liu757

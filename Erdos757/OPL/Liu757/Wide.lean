module

public import OPL.Liu757.WeakBlocks

@[expose] public section

/-!
# The one-component case, also for a cubic essential point
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}

structure Wide (O E B F : Family α) (b : Frame α) (v : α) : Prop where
  sharp : Sharp O E
  lin : IsL3 (E ∩ O)
  here : v ∈ verts E
  near : Inc E {v} = F
  far : del E {v} = B
  room : verts B = verts E \ {v}
  cubic : F.card = 3
  ordinary : F ⊆ O
  small : Challenge O B
  val : 2 ≤ pot O B
  on : b.On O B
  intact : credit B b.int = 2
  top : 0 ≤ excess O B

namespace Wide

variable (h : Wide O E B F b v)
include h


lemma sub : B ⊂ E :=
  h.far ▸ pin_delete (Finset.singleton_subset_iff.mpr h.here) (Finset.singleton_nonempty _)

lemma out : F = E \ B := by rw [←h.near,←h.far,inc_del]

lemma member (he : e ∈ F) : e ∈ E ∩ O :=
  Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (h.out ▸ he : e ∈ E \ B)).1,h.ordinary he⟩

lemma edge (he : e ∈ F) : e.card = 3 := h.lin.card3 _ (h.member he)

lemma hub (he : e ∈ F) : v ∈ e := by
  have h' := (mem_inc.mp (h.near.symm ▸ he : e ∈ Inc E {v})).2
  simpa using h'

lemma avoid : v ∉ verts B := by simp [h.room]

lemma away : v ∉ b.int := fun hv => h.avoid (h.on.inside hv)

lemma size (he : e ∈ F) : (b.read e).card ≤ 2 := by
  rw [b.read_card]
  have hs : insert v (e ∩ b.int) ⊆ e := Finset.insert_subset (h.hub he) Finset.inter_subset_left
  have h' := Finset.card_le_card hs
  rw [h.edge he,Finset.card_insert_of_notMem (fun hi => h.away (Finset.mem_inter.mp hi).2)] at h'
  omega

lemma unique (he : e ∈ F) (hf : f ∈ F) (hn : e ≠ f) (hx : x ∈ e) (hy : x ∈ f) :
    x = v := by
  by_contra h'
  have hs : ({x,v} : Finset α) ⊆ e ∩ f := Finset.subset_inter
    (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr (h.hub he)))
    (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr (h.hub hf)))
  have hh := (Finset.card_le_card hs).trans (h.lin.linear _ (h.member he) _ (h.member hf) hn)
  rw [Finset.card_pair h'] at hh
  omega

lemma off (he : e ∈ F) (hx : x ∈ e) (hne : x ≠ v) : x ∈ verts B := by
  rw [h.room]
  exact Finset.mem_sdiff.mpr ⟨subset_verts (Finset.mem_inter.mp (h.member he)).1 hx,
    fun heq => hne (Finset.mem_singleton.mp heq)⟩

lemma ready (hx : x ∈ verts B) (hn : x ∉ b.int) : Available (del B b.int) x :=
  h.small.available_one ⟨h.on.fits,by rw [h.intact];decide⟩ h.top hx hn

lemma avail (hx : x ∈ b.ext) : Available (del B b.int) x :=
  h.ready (h.on.ends hx) (Finset.disjoint_left.mp b.disj hx)

lemma occupy (he : e ∈ F) (hs : (b.read e).card ≤ 1) :
    ∃ x ∈ e, x ∈ verts B ∧ x ∉ b.int := by
  rw [b.read_card] at hs
  have hh := Finset.card_sdiff_add_card_inter e b.int
  have hk := h.edge he
  have hp : ¬e \ b.int ⊆ {v} := fun hj => by
    have := Finset.card_le_card hj
    rw [Finset.card_singleton] at this
    omega
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp hp
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  exact ⟨x,hx,h.off he hx (fun heq => hx' (Finset.mem_singleton.mpr heq)),hn⟩

lemma no_extension (hr : Minimum (del B b.int) T)
    (hs : IsTransversal b.rows (U ∪ T)) (hh : IsTransversal F (U ∪ T))
    (hc : U.card ≤ 3) : False := by
  have hg := h.on.drop (by rw [h.intact];decide) h.small.piece
  rw [←h.on.intact h.intact] at hs
  have hp := join_covers (enlarge hr.1 (Finset.subset_union_right (s₁:=U))) hs
  rw [combine] at hp
  exact h.sharp.piece.no_can h.sub ⟨_,optimal hp
    ((Finset.card_union_le ..).trans (by rw [hr.2,hg];omega)),h.out ▸ hh⟩

end Wide
end Liu757

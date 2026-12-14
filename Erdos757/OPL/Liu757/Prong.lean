module

public import OPL.Liu757.Rack

@[expose] public section

/-!
# The three single contacts isolate a row after deleting the essential point
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


open Block

structure Prong (E B F : Family α) (g : Finset α) (x : α) : Prop where
  high : 4 ≤ deg E x
  live : g ∈ B
  touch : ∀ e ∈ F, ¬Disjoint e g
  rigid : ∀ e ∈ B, ¬Disjoint e g → e = g ∨ x ∈ e

namespace Wide
variable (h : Wide O E B F b v)
include h

lemma prong (hk : Needle (F.image b.read) b.t) :
    ∃ g x, Prong E B F g x := by
  obtain ⟨A,ha,hai,_,he,h8,ht⟩ := hk
  have hq : A.image b.g ∈ b.rows := Finset.mem_image_of_mem _ ha
  have hs : A.image b.g ⊆ b.int := Finset.image_subset_image hai
  refine ⟨A.image b.g,b.g 8, h8.trans ((b.atBase 8).trans
    (deg_subset (h.on.sub.trans h.sub.1) _)),h.on.sub hq,?_,?_⟩
  · intro e hg
    have hm := Finset.mem_image_of_mem b.read hg
    rw [he] at hm
    obtain ⟨i,hi,hg'⟩ := Finset.mem_image.mp hm
    have hy : i ∈ b.read e := hg' ▸ Finset.mem_singleton_self _
    exact Finset.not_disjoint_iff.mpr ⟨b.g i,(Finset.mem_filter.mp hy).2,
      Finset.mem_image_of_mem _ hi⟩
  intro e hg hh
  have hm : e ∈ Inc B b.int := mem_inc.mpr ⟨hg,fun hd => hh (hd.mono_right hs)⟩
  rw [h.on.intact h.intact] at hm
  obtain ⟨L,hl,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp hh
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,hij⟩ := Finset.mem_image.mp hx'
  rcases ht L hl (Finset.not_disjoint_iff.mpr ⟨i,hi,b.inj hij ▸ hj⟩) with hk|hk
  · exact Or.inl (congrArg (Finset.image b.g) hk)
  exact Or.inr (Finset.mem_image_of_mem _ hk)

lemma reject_prong (hg : Prong E B F g x) (hs : D ⊆ E ∩ O)
    (hp : Planted E v D) (h3 : ∀ i ∈ verts D, deg E i ≤ 3) : False := by
  have hv : v ∉ g := fun hh => h.avoid (subset_verts hg.live hh)
  have hx : x ∉ verts D := fun hh => hg.high.not_gt (lt_of_le_of_lt (h3 _ hh) (by decide))
  have hdb : del D {v} ⊆ B := by
    rw [←h.far]
    intro e he
    exact mem_del.mpr ⟨hp.sub (mem_del.mp he).1,(mem_del.mp he).2⟩
  have hr : ∀ e ∈ del D {v}, ¬Disjoint e g → e = g := by
    intro e he ht
    exact (hg.rigid _ (hdb he) ht).resolve_right
      (fun hh => hx (subset_verts (mem_del.mp he).1 hh))
  obtain ⟨e,he,hve⟩ := hp.row
  have hf : e ∈ F := h.near ▸ mem_fan.mpr ⟨hp.sub he,hve⟩
  obtain ⟨z,hz,hzg⟩ := Finset.not_disjoint_iff.mp (hg.touch _ hf)
  have hn : z ≠ v := fun hh => hv (hh ▸ hzg)
  obtain ⟨f,hf',hzf⟩ := mem_verts.mp (hp.covers (Finset.mem_sdiff.mpr
    ⟨subset_verts he hz,by simpa using hn⟩))
  have hgd : g ∈ del D {v} :=
    hr f hf' (Finset.not_disjoint_iff.mpr ⟨z,hzf,hzg⟩) ▸ hf'
  have hne : e ≠ g := fun hh => hv (hh ▸ hve)
  have hline := h.lin.linear _ (hs he) _ (hs (mem_del.mp hgd).1) hne
  have hsize := h.edge hf
  have hnot : ¬ e ⊆ insert v g := by
    intro h'
    have hk := Finset.card_le_card (show e ⊆ insert v (e ∩ g) from by
      intro y hy
      exact Finset.mem_insert.mpr ((Finset.mem_insert.mp (h' hy)).imp_right
        (fun ht => Finset.mem_inter.mpr ⟨hy,ht⟩)))
    have := Finset.card_insert_le v (e ∩ g);omega
  obtain ⟨y,hy,hout⟩ := Finset.not_subset.mp hnot
  obtain ⟨hyv,hyg⟩ := not_or.mp (mt Finset.mem_insert.mpr hout)
  obtain ⟨u,hu,hyu⟩ := mem_verts.mp (hp.covers (Finset.mem_sdiff.mpr
    ⟨subset_verts he hy,by simpa using hyv⟩))
  have hut : (del D {v} \ {g}).Nonempty :=
    ⟨u,Finset.mem_sdiff.mpr ⟨hu,fun hh => hyg (Finset.mem_singleton.mp hh ▸ hyu)⟩⟩
  obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp
    (hp.united _ (Finset.singleton_subset_iff.mpr hgd) (Finset.singleton_nonempty _) hut)
  obtain ⟨r,hr',hi⟩ := mem_verts.mp hi
  rw [Finset.mem_singleton.mp hr'] at hi
  obtain ⟨l,hl,hil⟩ := mem_verts.mp hj
  exact (Finset.mem_sdiff.mp hl).2 (Finset.mem_singleton.mpr
    (hr l (Finset.mem_sdiff.mp hl).1 (Finset.not_disjoint_iff.mpr ⟨i,hil,hi⟩)))

end Wide
end Liu757

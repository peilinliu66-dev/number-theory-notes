module

public import OPL.Liu757.Project

@[expose] public section

/-!
# Identifying or removing one pendant vertex (Liu §§7–8)
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}

lemma Risk.many (h : Risk O E) : 1 < E.card := by
  by_contra! hn
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp (hn.antisymm (Finset.card_pos.mpr h.piece.ne))
  subst E
  have hp := h.cost
  have hh := h.piece.twice
  have hk : 2 ≤ e.card := h.big (Finset.mem_singleton_self _)
  simp only [pot,potOn,verts,bill,Finset.singleton_biUnion,id_eq,Finset.sum_singleton] at hp
  rw [Finset.card_singleton] at hh
  by_cases ht : e.card = 2
  · rw [fee_pair O ht] at hp
    omega
  have := (fee_range O e).1
  omega

structure Pendant (E : Family α) (e : Finset α) (x : α) : Prop where
  edge : e ∈ E
  tip : x ∈ e
  only : ∀ {g}, g ∈ E → x ∈ g → g = e

lemma pendant_iff : (∃ e, Pendant E e x) ↔ deg E x = 1 := by
  rw [←inc_singleton,Finset.card_eq_one]
  constructor
  · rintro ⟨e,h⟩
    refine ⟨e,?_⟩
    ext f
    simp only [mem_inc,Finset.disjoint_singleton_right,not_not,Finset.mem_singleton]
    exact ⟨fun hh => h.only hh.1 hh.2,fun he => he.symm ▸ ⟨h.edge,h.tip⟩⟩
  rintro ⟨e,he⟩
  have hx := mem_inc.mp (show e ∈ Inc E {x} by simp [he])
  refine ⟨e,hx.1,by simpa using hx.2,?_⟩
  intro g hg hx
  exact Finset.mem_singleton.mp (he ▸ mem_inc.mpr ⟨hg,by simpa using hx⟩ : g ∈ {e})

lemma Minimum.irredundant (h : Minimum E T) (hx : x ∈ T) :
    ∃ e ∈ E, x ∈ e ∧ ∀ y ∈ e, y ∈ T → y = x := by
  by_contra! hn
  have hc : IsTransversal E (T.erase x) := by
    intro e he
    by_cases hxe : x ∈ e
    · obtain ⟨y,hy,ht,hyx⟩ := hn e he hxe
      exact ⟨y,Finset.mem_inter.mpr ⟨hy,Finset.mem_erase.mpr ⟨hyx,ht⟩⟩⟩
    obtain ⟨y,hy⟩ := h.1 e he
    obtain ⟨hy,hT⟩ := Finset.mem_inter.mp hy
    exact ⟨y,Finset.mem_inter.mpr ⟨hy,Finset.mem_erase.mpr
      ⟨by rintro rfl;contradiction,hT⟩⟩⟩
  have := tau_le hc
  have := Finset.card_erase_add_one hx
  have := h.2
  omega

namespace Pendant

variable (h : Pendant E e x)
include h

lemma here : x ∈ verts E := subset_verts h.edge h.tip

lemma isolated : x ∉ verts (E.erase e) := by
  intro hx
  obtain ⟨f,hf,hx⟩ := mem_verts.mp hx
  exact (Finset.mem_erase.mp hf).1 (h.only (Finset.mem_erase.mp hf).2 hx)

lemma lonely (hy : y ∈ e) (hn : y ≠ x) : ¬Compatible E x y := by
  rintro ⟨T,hT,hx,ht⟩
  obtain ⟨g,hg,hx,h'⟩ := hT.irredundant hx
  rw [h.only hg hx] at h'
  exact hn (h' y hy ht)

lemma fails (he : 2 ≤ e.card) : ¬PairCompatible E := by
  have hk := Finset.card_erase_add_one h.tip
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (e.erase x).card by omega)
  obtain ⟨hn,hy⟩ := Finset.mem_erase.mp hy
  exact fun hh => h.lonely hy hn (hh _ h.here _ (subset_verts h.edge hy))

lemma triple (hp : Risk O E) : e.card = 3 := by
  have hm := hp.piece.ports h.edge hp.many
  have hs : e ∩ verts (E.erase e) ⊆ e.erase x := by
    intro y hy
    obtain ⟨hy,hv⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact h.isolated hv,hy⟩
  have := hm.trans (Finset.card_le_card hs)
  have := Finset.card_erase_add_one h.tip
  have := hp.admiss.size e h.edge
  omega

lemma pivot (y : α) :
    project (fuse x y) E = insert (e.image (fuse x y)) (E.erase e) := by
  calc
    _ = project (fuse x y) (insert e (E.erase e)) := by rw [Finset.insert_erase h.edge]
    _ = _ := by
      rw [project,Finset.image_insert]
      congr 1
      exact (Finset.image_congr (g:=id) (fun f hf => fuse_same
        (show x ∉ f from fun hx => h.isolated (subset_verts hf hx)))).trans Finset.image_id

lemma vtx (hy : y ∈ verts E) (hn : y ≠ x) :
    verts (project (fuse x y) E) = (verts E).erase x := by
  rw [project_verts,fuse_add h.here,Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨hn,hy⟩)]

end Pendant

lemma Good.quiet (h : Good O E) (hp : 2 ≤ pot O E) (hl : L O E = 0) :
    pot O E = 2 ∧ PairCompatible E := by
  rcases h.bound with hh|⟨ht,_,hh⟩
  · unfold excess at hh;omega
  exact ⟨ht,hh⟩

end Liu757

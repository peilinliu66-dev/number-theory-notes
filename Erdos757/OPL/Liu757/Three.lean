module

public import OPL.Liu757.Four

@[expose] public section

/-!
# Forced location of three equality requirements
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a b : Frame α} {u v i l : α}


namespace Peel

variable (h : Peel O E a B) {r₁ r₂ J₁ J₂ J₃ : Finset α}
include h


lemma not_slack (hen : a.ext = {u,v}) (ht : surplus E B a = {e})
    (hz : idle O E B = 1) (hi : I ∈ layout O B) (hu : u ∈ I) : False := by
  have he : e ∈ surplus E B a := by simp [ht]
  have hb := h.budget
  rw [ht,Finset.card_singleton,hz] at hb
  have hT := h.good.tight (by omega) (chosen_scored hi).live
  obtain ⟨J₁,hj,hj',⟨g,x⟩,hp,hx⟩ := outside_layout h.proper.1 {I}
    (O := O) (by rw [h.ports_exact,hz,ht,Finset.card_singleton,Finset.card_singleton]
                 have := h.live;omega)
  have hd := (chosen O B).1.disj hi hj (Ne.symm (mt Finset.mem_singleton.mpr hj'))
  have hq := hT.extra _ _ (chosen_scored hi) (chosen_scored hj) hd u hu x hx
  rcases h.port_case hp with ha|⟨hg,hx'⟩
  · rw [hen] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact Finset.disjoint_left.mp hd hu hx
    obtain ⟨y,hy⟩ := h.active he
    exact h.no_one hen ht hy (hq _ (Finset.mem_inter.mp hy).2)
  have hge : g = e := by simpa [ht] using hg
  subst g
  apply h.no_one hen ht hx'
  apply (hq v (h.ends (by simp [hen]))).mono
  simp [Finset.insert_subset_iff]

lemma no_slack (ht : surplus E B a = {e}) :
    idle O E B = 0 ∧ excess O B = 1 := by
  have hb := h.budget
  have hl := h.ordinary_excess
  rw [ht,Finset.card_singleton] at hb
  by_cases hz : idle O E B = 0
  · exact ⟨hz,by omega⟩
  have hz' : idle O E B = 1 := by omega
  obtain ⟨u,v,huv,hen⟩ := Finset.card_eq_two.mp a.two
  obtain ⟨r₁,_,hp⟩ := h.end_port (show u ∈ a.ext by simp [hen])
  obtain ⟨r₂,_,hq⟩ := h.end_port (show v ∈ a.ext by simp [hen])
  rcases idle_either h.proper.1 hz'.le hp hq (fun h => huv (congrArg Prod.snd h)) with
      ⟨I,hi,hu⟩|⟨I,hi,hv⟩
  · exact False.elim (h.not_slack hen ht hz' hi hu)
  exact False.elim (h.not_slack (hen.trans (Finset.pair_comm ..)) ht hz' hi hv)

lemma force_touch (hen : a.ext = {u,v}) (ht : surplus E B a = {e})
    (hi : I ∈ layout O B) (hj : J₁ ∈ layout O B) (hij : I ≠ J₁)
    (hu : u ∈ I) (hv : v ∈ J₁) (hp : (r₁,u) ∈ ports E B) (hr : r₁ ∈ a.rows) :
    Intact O B I ∧ ∃ x ∈ e ∩ verts B, x ∈ I := by
  have he : e ∈ surplus E B a := by simp [ht]
  obtain ⟨hz,hb⟩ := h.no_slack ht
  have hd := (chosen O B).1.disj
  have hq : ∀ x ∈ e ∩ verts B, x ∈ I ∨ x ∈ J₁ := by
    intro x hx
    obtain ⟨J₂,hk,hx'⟩ := idle_inside h.proper.1 hz (h.other_port he hx)
    by_cases hik : I = J₂
    · exact .inl (hik.symm ▸ hx')
    by_cases hjk : J₁ = J₂
    · exact .inr (hjk.symm ▸ hx')
    exact False.elim (h.no_one hen ht hx ((h.good.three hb.ge).single _ _ _
      (chosen_scored hi) (chosen_scored hj) (chosen_scored hk)
      (hd hi hj hij) (hd hi hk hik) (hd hj hk hjk) _ hu _ hv _ hx'))
  have hh : ∃ x ∈ e ∩ verts B, x ∈ I := by
    by_contra! hn
    obtain ⟨r₂,hs,hq'⟩ := h.end_port (show v ∈ a.ext by simp [hen])
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (h.other_card he).1
    have hne : r₂ ≠ e := fun heq => (Finset.mem_sdiff.mp he).2 (heq ▸ hs)
    exact no_third h.proper.1 hz hj hq' (h.other_port he hx) (h.other_port he hy)
      (fun h => hne (congrArg Prod.fst h)) (fun h => hne (congrArg Prod.fst h))
      (fun h => hxy (congrArg Prod.snd h)) hv ((hq x hx).resolve_left (hn x hx))
      ((hq y hy).resolve_left (hn y hy))
  obtain ⟨x,hx,hx'⟩ := hh
  have hne : r₁ ≠ e := fun heq => (Finset.mem_sdiff.mp he).2 (heq ▸ hr)
  exact ⟨shared_intact h.proper.1 hz hi hp (h.other_port he hx)
    (fun h => hne (congrArg Prod.fst h)) hu hx',x,hx,hx'⟩

lemma shared_ends (ht : surplus E B a = {e}) :
    ∃ I ∈ layout O B, Intact O B I ∧ a.ext ⊆ I := by
  obtain ⟨hz,hb⟩ := h.no_slack ht
  obtain ⟨u,v,huv,hen⟩ := Finset.card_eq_two.mp a.two
  obtain ⟨r₁,hr,hp⟩ := h.end_port (show u ∈ a.ext by simp [hen])
  obtain ⟨r₂,hs,hq⟩ := h.end_port (show v ∈ a.ext by simp [hen])
  obtain ⟨I,hi,hu⟩ := idle_inside h.proper.1 hz hp
  obtain ⟨J₁,hj,hv⟩ := idle_inside h.proper.1 hz hq
  by_cases hij : I = J₁
  · subst J₁
    refine ⟨I,hi,shared_intact h.proper.1 hz hi hp hq (fun h => huv (congrArg Prod.snd h))
      hu hv,?_⟩
    rw [hen,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hu,hv⟩
  obtain ⟨iI,x,hx,hx'⟩ := h.force_touch hen ht hi hj hij hu hv hp hr
  have iJ := (h.force_touch (hen.trans (Finset.pair_comm ..)) ht hj hi (Ne.symm hij) hv hu hq hs).1
  apply False.elim
  apply h.no_one hen ht hx
  apply ((h.good.three hb.ge).double _ _ iI iJ ((chosen O B).1.disj hi hj hij)
    _ hu _ hx' _ hv).mono
  simp [Finset.insert_subset_iff]

end Peel

end Liu757

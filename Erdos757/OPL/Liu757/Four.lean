module

public import OPL.Liu757.Gauge

@[expose] public section

/-!
# Equality reduction: four requirements are impossible
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}

variable {a b : Frame α} {u v i l : α}


namespace Peel

variable (h : Peel O E a B) {r₁ r₂ J₁ J₂ J₃ : Finset α}
include h


lemma no_two_split (hen : a.ext = {u,v}) (ht : surplus E B a = {e,f})
    (h₀ : idle O E B = 0) (hT : TightRules O B)
    (hi : I ∈ layout O B) (hj : J₁ ∈ layout O B) (hk : J₂ ∈ layout O B)
    (hij : I ≠ J₁) (hik : I ≠ J₂) (hjk : J₁ ≠ J₂)
    (hu : u ∈ I) (hv : v ∈ J₁) (hx : x ∈ J₂) (hx' : x ∈ e ∩ verts B) : False := by
  have hf : f ∈ surplus E B a := by simp [ht]
  obtain ⟨y,hy⟩ := h.active hf
  obtain ⟨J₃,hl,hy'⟩ := idle_inside h.proper.1 h₀ (h.other_port hf hy)
  exact h.no_two hen ht hx' hy (hT.four hi hj hk hl hij hik hjk hu hv hx hy')

lemma no_two_apart (hen : a.ext = {u,v}) (ht : surplus E B a = {e,f})
    (h₀ : idle O E B = 0) (hT : TightRules O B)
    (hi : I ∈ layout O B) (hj : J₁ ∈ layout O B) (hij : I ≠ J₁)
    (hu : u ∈ I) (hv : v ∈ J₁) (hz : 6 < (ports E B).card) : False := by
  have hcard : 2 * ({I,J₁} : Family α).card + idle O E B < (ports E B).card := by
    rw [Finset.card_pair hij]
    omega
  obtain ⟨J₂,hk,hk',⟨g,x⟩,hg,hx⟩ := outside_layout h.proper.1 _ hcard
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk'
  have hik := Ne.symm hk'.1
  have hjk := Ne.symm hk'.2
  rcases h.port_case hg with ha|⟨htg,hx'⟩
  · rw [hen] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact Finset.disjoint_left.mp ((chosen O B).1.disj hi hk hik) hu hx
    exact Finset.disjoint_left.mp ((chosen O B).1.disj hj hk hjk) hv hx
  rw [ht] at htg
  simp only [Finset.mem_insert,Finset.mem_singleton] at htg
  rcases htg with rfl|rfl
  · exact h.no_two_split hen ht h₀ hT hi hj hk hij hik hjk hu hv hx hx'
  exact h.no_two_split hen (ht.trans (Finset.pair_comm ..)) h₀ hT hi hj hk
    hij hik hjk hu hv hx hx'

lemma port_out (h₀ : idle O E B = 0) (hi : I ∈ layout O B)
    (hr : r₁ ∈ a.rows) (hs : r₂ ∈ a.rows)
    (hp : (r₁,u) ∈ ports E B) (hq : (r₂,v) ∈ ports E B)
    (huv : u ≠ v) (hu : u ∈ I) (hv : v ∈ I)
    (he : e ∈ surplus E B a) (hx : x ∈ e ∩ verts B) : x ∉ I := by
  intro hx'
  have hn := (Finset.mem_sdiff.mp he).2
  exact no_third h.proper.1 h₀ hi hp hq (h.other_port he hx)
    (fun h => huv (congrArg Prod.snd h))
    (fun h => hn ((show r₁ = e from congrArg Prod.fst h) ▸ hr))
    (fun h => hn ((show r₂ = e from congrArg Prod.fst h) ▸ hs)) hu hv hx'

lemma other_choice (h₀ : idle O E B = 0)
    (he : e ∈ surplus E B a) (hf : f ∈ surplus E B a) (hef : e ≠ f)
    (hj : J₁ ∈ layout O B) (hx : x ∈ e ∩ verts B) (hx' : x ∈ J₁) :
    ∃ y ∈ f ∩ verts B, y ∉ J₁ := by
  obtain ⟨y,hy,z,hz,hyz⟩ := Finset.one_lt_card.mp (h.other_card hf).1
  by_contra! hn
  exact no_third h.proper.1 h₀ hj (h.other_port he hx) (h.other_port hf hy)
    (h.other_port hf hz) (fun h => hef (congrArg Prod.fst h))
    (fun h => hef (congrArg Prod.fst h)) (fun h => hyz (congrArg Prod.snd h))
    hx' (hn y hy) (hn z hz)

theorem not_two : (surplus E B a).card ≠ 2 := by
  intro hm
  obtain ⟨u,v,huv,hen⟩ := Finset.card_eq_two.mp a.two
  obtain ⟨e,f,hef,ht⟩ := Finset.card_eq_two.mp hm
  have he : e ∈ surplus E B a := by simp [ht]
  have hf : f ∈ surplus E B a := by simp [ht]
  have h₁ := h.budget
  have h₂ := h.ordinary_excess
  have h₀ : idle O E B = 0 := by omega
  have h₃ : excess O B = 2 := by omega
  obtain ⟨r₁,hr,hp⟩ := h.end_port (show u ∈ a.ext by simp [hen])
  obtain ⟨r₂,hs,hq⟩ := h.end_port (show v ∈ a.ext by simp [hen])
  obtain ⟨I,hi,hu⟩ := idle_inside h.proper.1 h₀ hp
  obtain ⟨J₁,hj,hv⟩ := idle_inside h.proper.1 h₀ hq
  have hT := h.good.tight h₃ (chosen_scored hi).live
  by_cases hij : I = J₁
  · subst J₁
    obtain ⟨x,hx⟩ := h.active he
    obtain ⟨J₁,hj,hx'⟩ := idle_inside h.proper.1 h₀ (h.other_port he hx)
    obtain ⟨y,hy,hy₀⟩ := h.other_choice h₀ he hf hef hj hx hx'
    obtain ⟨J₂,hk,hy'⟩ := idle_inside h.proper.1 h₀ (h.other_port hf hy)
    have hij : I ≠ J₁ := fun hh => h.port_out h₀ hi hr hs hp hq huv hu hv he hx (hh.symm ▸ hx')
    have hik : I ≠ J₂ := fun hh => h.port_out h₀ hi hr hs hp hq huv hu hv hf hy (hh.symm ▸ hy')
    have hjk : J₁ ≠ J₂ := fun hh => hy₀ (hh.symm ▸ hy')
    have hd := (chosen O B).1.disj
    exact h.no_two hen ht hx hy (hT.double _ _ _ (chosen_scored hi) (chosen_scored hj)
      (chosen_scored hk) (hd hi hj hij) (hd hi hk hik) (hd hj hk hjk) _ hu _ hv _ hx' _ hy')
  exact h.no_two_apart hen ht h₀ hT hi hj hij hu hv (by
    rw [h.ports_exact];have := h.live;omega)

end Peel

end Liu757

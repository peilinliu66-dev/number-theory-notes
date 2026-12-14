module

public import OPL.Liu757.RimDark

@[expose] public section

/-!
# Removing a point of the second rail: four positions invisible to intact blocks
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


noncomputable def lamps (O D : Family α) := (layout O D).filter (fun I => credit D I = 2)

lemma mem_lamps (hi : I ∈ lamps O D) : Intact O D I :=
  ⟨(chosen_scored (Finset.mem_filter.mp hi).1).1,(Finset.mem_filter.mp hi).2⟩

lemma lamp_account (O D : Family α) :
    L O D = (layout O D).card + (lamps O D).card := by
  have hs : L O D = ∑ I ∈ layout O D, (1 + if credit D I = 2 then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro I hi
    rcases (chosen_scored hi).cases with h|h <;> simp [h.2]
  rw [hs,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul, Nat.mul_one,
    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_one]
  rfl

lemma lamp_min (h : Panel O E P) (hd : D ∈ P) {W : Finset (Port α)}
    (hw : W ⊆ ports E D) (hl : ∀ p ∈ W, ∀ I, Intact O D I → p.2 ∉ I) :
    3 * (lamps O D).card + W.card ≤ (ports E D).card := by
  let F := lamps O D
  have hF : F ⊆ layout O D := Finset.filter_subset ..
  have hv := (chosen O D).1.mono hF
  have hs : 3 * F.card ≤ (pos (E \ D) (verts F)).card := by
    have ht := Finset.sum_le_sum (s:=F) (f:=fun _ => 3) (g:=fun I => (pos (E \ D) I).card)
      (fun I hi => by
        have := h.sharp.third_head (h.inside _ hd).1 (hF hi)
        rwa [(mem_lamps hi).2] at this)
    rw [Finset.sum_const,smul_eq_mul,mul_comm] at ht
    exact ht.trans_eq (pos_sum hv.disj _)
  have hu : pos (E \ D) (verts F) ⊆ ports E D \ W := by
    intro p hp
    refine Finset.mem_sdiff.mpr ⟨pos_mono (Finset.Subset.refl _) hv.sub hp,?_⟩
    intro hp'
    obtain ⟨I,hi,hp''⟩ := mem_verts.mp (mem_pos.mp hp).2.1
    exact hl _ hp' I (mem_lamps hi) hp''
  exact (Nat.add_le_add (hs.trans (Finset.card_le_card hu)) (le_refl W.card)).trans_eq
    (Finset.card_sdiff_add_card_eq_card hw)

namespace Quay
variable (d : Quay α)

def watch (D : Family α) (f : Finset α) (i : α) : Port α :=
  if f ∈ D then (d.bar,i) else (f,d.ρ 0)

def fourPoints (D : Family α) : Finset (Port α) :=
  {(d.sOne,d.ρ 1), (d.sOne,d.ρ 0), d.watch D d.sTwo (d.ρ 4),d.watch D d.sThree (d.ρ 6)}

lemma fourPointCard (D : Family α) : (d.fourPoints D).card = 4 := by
  have h12 : d.sOne ≠ d.sTwo := fun h => by
    have ha : d.ρ 1 ∈ d.sTwo := h ▸ show _ ∈ d.sOne by simp [sOne]
    simp [sTwo,d.name] at ha
  have h13 : d.sOne ≠ d.sThree := fun h => by
    have ha : d.ρ 1 ∈ d.sThree := h ▸ show _ ∈ d.sOne by simp [sOne]
    simp [sThree,d.name] at ha
  have h23 : d.sTwo ≠ d.sThree := fun h => by
    have ha : d.ρ 3 ∈ d.sThree := h ▸ show _ ∈ d.sTwo by simp [sTwo]
    simp [sThree,d.name] at ha
  unfold fourPoints watch
  split_ifs <;> simp [d.name,h12,h13,h23]

end Quay
namespace Ashore
variable [Infinite α] {d : Quay α} (h : Ashore d (d.ρ 2) P D)
include h

lemma watchDark (he : {d.ρ 0,u,v} ∈ d.E) (hu : u ∈ d.Z) (hv : v ∈ d.bar) :
    d.watch D {d.ρ 0,u,v} v ∈ ports d.E D ∧
    ∀ I, Intact d.Q D I → (d.watch D {d.ρ 0,u,v} v).2 ∉ I := by
  rw [Quay.watch]
  split_ifs with hh
  · exact ⟨mem_ports.mpr ⟨rejected_at h.picked h.lostBar,subset_verts hh (by simp),hv⟩,
      fun _ hi => h.darkTip hi hh hu⟩
  exact ⟨mem_ports.mpr ⟨Finset.mem_sdiff.mpr ⟨he,hh⟩,h.keptHub,by simp⟩,
    fun _ hi => h.darkHub hi⟩

lemma fourDark (p : Port α) (hp : p ∈ d.fourPoints D) : p ∈ ports d.E D ∧
    ∀ I, Intact d.Q D I → p.2 ∉ I := by
  simp only [Quay.fourPoints,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact ⟨mem_ports.mpr ⟨rejected_at h.picked h.lostOne,subset_verts h.mark d.oneYes,
      by simp [Quay.sOne]⟩,fun _ hi => Finset.disjoint_left.mp (h.darkZ hi) d.oneYes⟩
  · exact ⟨mem_ports.mpr ⟨rejected_at h.picked h.lostOne,h.keptHub,d.oneNo⟩,
      fun _ hi => h.darkHub hi⟩
  · exact h.watchDark (v:=d.ρ 4) d.twoIn d.twoYes (by simp [Quay.bar])
  exact h.watchDark (v:=d.ρ 6) d.threeIn d.threeYes (by simp [Quay.bar])

lemma fourDarkCost : 3 * (lamps d.Q D).card + 4 ≤ (ports d.E D).card := by
  rw [←d.fourPointCard D]
  exact lamp_min h.toPanel h.picked (fun _ hp => (h.fourDark _ hp).1)
    (fun _ hp => (h.fourDark _ hp).2)

lemma oneDarkCost : L d.Q D + (layout d.Q D).card + 1 ≤ (ports d.E D).card := by
  have hs := h.sharp.compact h.sub
  have hx := compact_subset d.E d.Q D
  have hn : (d.sOne,d.ρ 1) ∈ ports d.E D \ compressed d.E d.Q D := by
    refine Finset.mem_sdiff.mpr ⟨(h.fourDark _ (by simp [Quay.fourPoints])).1,fun hp => ?_⟩
    exact h.starDark h.lostOne d.oneYes (by simp [Quay.sOne]) (mem_pos.mp hp).2.1
  have := Finset.card_pos.mpr ⟨_,hn⟩
  have := Finset.card_sdiff_add_card_eq_card hx
  omega

lemma rimPrice : 3 * pot d.Q D + 1 ≤ ((ports d.E D).card : ℤ) := by
  have h1 := h.fourDarkCost
  have h2 := h.oneDarkCost
  have hh := lamp_account d.Q D
  have h3 := h.noGem
  by_cases hs : excess d.Q D = 2 ∧ 0 < L d.Q D
  · have hh' : lamps d.Q D = layout d.Q D := by
      exact Finset.filter_eq_self.mpr (fun I hi =>
        (((h.good D h.picked).tight hs.1 hs.2).intact _ (chosen_scored hi)).2)
    rw [hh'] at h1 hh
    unfold excess at *
    omega
  unfold excess at *
  omega

end Ashore
end Liu757

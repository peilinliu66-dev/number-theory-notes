module

public import OPL.Liu757.PairCert

@[expose] public section

/-!
# Lifting a finite redundancy certificate with arbitrary exterior choices
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


variable {β : Type*} [DecidableEq β] {R₀ T₀ : Family β} {s₀ : Finset β} {φ : β → α}


def salvage (D : Family β) (d : Finset β) (repl : Finset β → Finset β) : Prop :=
  ∀ s ∈ (verts D).powerset, (∀ e ∈ D.erase d, (e ∩ s).Nonempty) →
    (∀ e ∈ D, (e ∩ repl s).Nonempty) ∧ (repl s).card ≤ s.card ∧
    (∀ x ∈ s, deg D x ≤ 2 → x ∈ repl s)

instance (D : Family β) (d : Finset β) (repl : Finset β → Finset β) :
    Decidable (salvage D d repl) := by unfold salvage;infer_instance

def saveEight (s : Finset (Fin 9)) : Finset (Fin 9) :=
  if 2 ∈ s then {0,4} ∪ (s ∩ {2,5,8})
  else if 5 ∈ s then {1,3} ∪ (s ∩ {2,5,8})
  else if 8 ∈ s then {6,7,8}
  else {0,2,4}

set_option maxHeartbeats 2000000 in
lemma rescue : salvage eightK {0,3,8} saveEight := by decide +kernel

lemma hit_print (hi : Function.Injective φ) (h : IsTransversal (printRows φ R₀) (s₀.image φ)) :
    IsTransversal R₀ s₀ := by
  intro e he
  obtain ⟨x,hx⟩ := h _ (Finset.mem_image_of_mem (Finset.image φ) he)
  obtain ⟨he,hs⟩ := Finset.mem_inter.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
  exact ⟨j,Finset.mem_inter.mpr ⟨hj,by simpa [Finset.mem_image,hi.eq_iff] using hs⟩⟩

lemma print_hit (φ : β → α) (h : IsTransversal R₀ s₀) :
    IsTransversal (printRows φ R₀) (s₀.image φ) := by
  intro e he
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨i,hi⟩ := h _ hg
  obtain ⟨hg,hs⟩ := Finset.mem_inter.mp hi
  exact ⟨φ i,Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hg,Finset.mem_image_of_mem _ hs⟩⟩

lemma exclude_salvage {repl : Finset β → Finset β} (h : Piece E)
    (hi : Function.Injective φ) (hm : A = printRows φ R₀) (hs : A ⊆ E)
    (hd : ∀ x ∈ verts A, deg A x = deg E x ∨ deg A x ≤ 2)
    (he : s₀ ∈ R₀) (hr : salvage R₀ s₀ repl) : False := by
  obtain ⟨T,hT,hc,_⟩ := h.crit.saving h.clean (hs (show s₀.image φ ∈ A by rw [hm]; exact Finset.mem_image_of_mem _ he))
  obtain ⟨s,hv,hm'⟩ := name_pre (φ:=φ) (s₀:=verts R₀) (e:=T ∩ verts A)
    (by rw [←verts_print,←hm];exact Finset.inter_subset_right)
  have ht : IsTransversal (R₀.erase s₀) s := by
    apply hit_print hi
    intro g hg
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hne,he⟩ := Finset.mem_erase.mp ht
    have hta : t.image φ ∈ A := by rw [hm];exact Finset.mem_image_of_mem _ he
    obtain ⟨x,hx⟩ := hT.1 _ (Finset.mem_erase.mpr ⟨(Finset.image_injective hi).ne hne,hs hta⟩)
    obtain ⟨hx,hu⟩ := Finset.mem_inter.mp hx
    rw [←hm']
    exact ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_inter.mpr ⟨hu,subset_verts hta hx⟩⟩⟩
  obtain ⟨hc',hu,hretain⟩ := hr s (Finset.mem_powerset.mpr hv) ht
  have hf : IsTransversal A ((repl s).image φ) := by rw [hm];exact print_hit φ hc'
  have hf' : IsTransversal E ((repl s).image φ ∪ (T \ verts A)) := by
    intro g hg
    by_cases ha : g ∈ A
    · obtain ⟨x,hx⟩ := hf _ ha
      obtain ⟨hx,hv⟩ := Finset.mem_inter.mp hx
      exact ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_union_left _ hv⟩⟩
    have hne : g ≠ s₀.image φ := fun heq => ha (by rw [heq,hm];exact Finset.mem_image_of_mem _ he)
    obtain ⟨x,hx⟩ := hT.1 g (Finset.mem_erase.mpr ⟨hne,hg⟩)
    obtain ⟨hx,hxt⟩ := Finset.mem_inter.mp hx
    refine ⟨x,Finset.mem_inter.mpr ⟨hx,?_⟩⟩
    by_cases hxa : x ∈ verts A
    · have hxe : x ∈ s.image φ := by rw [←hm'];exact Finset.mem_inter.mpr ⟨hxt,hxa⟩
      have h₁ := deg_split hs x
      have h₂ := deg_pos (subset_verts (Finset.mem_sdiff.mpr ⟨hg,ha⟩) hx)
      have h₃ := hd x hxa
      obtain ⟨i,hj,rfl⟩ := Finset.mem_image.mp hxe
      refine Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hretain i hj ?_))
      rw [←print_deg hi,←hm];omega
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxt,hxa⟩)
  have hb := (tau_le hf').trans (Finset.card_union_le ..)
  have hk := Finset.card_sdiff_add_card_inter T (verts A)
  rw [hm',Finset.card_image_of_injective _ hi] at hk
  rw [Finset.card_image_of_injective _ hi] at hb
  omega

end Liu757

module

public import OPL.Liu757.WideRead

@[expose] public section

/-!
# The exact F7 and Q8 row systems and peeling a degree-one vertex
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



def f7 : Family (Fin 7) := {{0,1,2},{0,3,4},{0,5,6},{1,3,5},{2,4,6}}
def q8 : Family (Fin 8) := {{6,0,1},{7,1,2},{6,2,3},{7,3,4},{6,4,5},{7,5,0}}

def embeds {β : Type*} (R : Family β) (g : β → α) (F : Family α) : Prop :=
  R.image (Finset.image g) ⊆ F

lemma f7_iff : F7Free E ↔ ∀ g : Fin 7 → α, Function.Injective g → ¬ embeds f7 g E := by
  simp only [F7Free,embeds,f7,Finset.image_insert,Finset.image_singleton,
    Finset.insert_subset_iff,Finset.singleton_subset_iff]

lemma q8_iff : Q8Free E ↔ ∀ g : Fin 8 → α, Function.Injective g → ¬ embeds q8 g E := by
  simp only [Q8Free,embeds,q8,Finset.image_insert,Finset.image_singleton,
    Finset.insert_subset_iff,Finset.singleton_subset_iff]

lemma peel {β : Type*} [DecidableEq β] {R : Family β} {g : β → α}
    (h : ∀ A ∈ R, ∀ i ∈ A, ∃ B ∈ R, B ≠ A ∧ i ∈ B)
    (hi : Function.Injective g) (hx : x ∈ e) (hn : x ∉ verts E)
    (hc : embeds R g (insert e E)) : embeds R g E := by
  intro f hf
  rcases Finset.mem_insert.mp (hc hf) with rfl|he
  · obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨B,hB,hn',hB'⟩ := h A hA i hi'
    have hh := (Finset.mem_insert.mp (hc (Finset.mem_image_of_mem _ hB))).resolve_left
      ((Finset.image_injective hi).ne hn')
    exact False.elim (hn (subset_verts hh (Finset.mem_image_of_mem _ hB')))
  exact he

lemma InQ.new_leaf (h : InQ E) (hl : IsL3 (insert e E))
    (hx : x ∈ e) (hn : x ∉ verts E) : InQ (insert e E) := by
  refine ⟨hl,f7_iff.mpr (fun g hi hc =>
    f7_iff.mp h.f7 g hi (peel (R:=Liu757.f7) (by decide +kernel) hi hx hn hc)),
    q8_iff.mpr (fun g hi hc =>
    q8_iff.mp h.q8 g hi (peel (R:=Liu757.q8) (by decide +kernel) hi hx hn hc)),?_⟩
  intro F hs he
  by_cases hE : e ∈ F
  · have hd : F.erase e ⊆ E := fun _ hg => (Finset.mem_insert.mp
      (hs (Finset.mem_erase.mp hg).2)).resolve_left (Finset.mem_erase.mp hg).1
    have hc := Finset.card_erase_add_one hE
    rcases (F.erase e).eq_empty_or_nonempty with hh|hh
    · have hg := Finset.card_le_card (subset_verts hE)
      rw [hl.card3 _ (Finset.mem_insert_self ..)] at hg
      rw [hh,Finset.card_empty] at hc
      omega
    have hm := h.gap _ hd hh
    have h' := Finset.card_le_card (Finset.insert_subset (subset_verts hE hx)
      (verts_mono (Finset.erase_subset e F)))
    rw [Finset.card_insert_of_notMem (fun hx' => hn (verts_mono hd hx'))] at h'
    omega
  exact h.gap _ (fun _ hg => (Finset.mem_insert.mp (hs hg)).resolve_left
    (fun hh => hE (hh ▸ hg))) he

end Liu757

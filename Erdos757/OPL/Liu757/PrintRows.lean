module

public import OPL.Liu757.NoRibbon

@[expose] public section

/-!
# Relabelling finite obstructions
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


variable {β : Type*} [DecidableEq β] {R₀ T₀ : Family β} {s₀ : Finset β} {φ : β → α}


abbrev printRows {α β : Type*} [DecidableEq α] (φ : β → α) (R₀ : Family β) :=
  R₀.image (Finset.image φ)

lemma verts_print (φ : β → α) (R₀ : Family β) :
    verts (printRows φ R₀) = (verts R₀).image φ := by
  ext x
  constructor
  · intro hx
    obtain ⟨e,he,hx⟩ := mem_verts.mp hx
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ (subset_verts hA hi)
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨A,hA,hi⟩ := mem_verts.mp hi
    exact subset_verts (Finset.mem_image_of_mem _ hA) (Finset.mem_image_of_mem _ hi)

lemma print_pre (hs : D ⊆ printRows φ R₀) :
    ∃ T₀ ⊆ R₀, D = printRows φ T₀ := by
  refine ⟨R₀.filter (fun e => e.image φ ∈ D), Finset.filter_subset ..,?_⟩
  refine Finset.Subset.antisymm ?_ ?_
  · intro e he
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp (hs he)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hA,he⟩)
  intro e he
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp he
  exact (Finset.mem_filter.mp hA).2

lemma name_pre (hs : e ⊆ s₀.image φ) : ∃ t ⊆ s₀, e = t.image φ := by
  refine ⟨s₀.filter (fun j => φ j ∈ e),Finset.filter_subset ..,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (hs hx)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hj,hx⟩)
  intro hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  exact (Finset.mem_filter.mp hj).2

lemma print_card (hi : Function.Injective φ) (R₀ : Family β) :
    (printRows φ R₀).card = R₀.card :=
  Finset.card_image_of_injective _ (Finset.image_injective hi)

lemma print_size (hi : Function.Injective φ) (R₀ : Family β) :
    (verts (printRows φ R₀)).card = (verts R₀).card := by
  rw [verts_print,Finset.card_image_of_injective _ hi]

lemma print_deg (hi : Function.Injective φ) (R₀ : Family β) (j₀ : β) :
    deg (printRows φ R₀) (φ j₀) = deg R₀ j₀ := by
  have hh : fan (printRows φ R₀) (φ j₀) = printRows φ (fan R₀ j₀) := by
    ext e
    constructor
    · intro he
      obtain ⟨he,hj⟩ := mem_fan.mp he
      obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_image_of_mem _ (mem_fan.mpr
        ⟨hA, by simpa [Finset.mem_image,hi.eq_iff] using hj⟩)
    intro he
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hA,hj⟩ := mem_fan.mp hA
    exact mem_fan.mpr ⟨Finset.mem_image_of_mem _ hA,Finset.mem_image_of_mem _ hj⟩
  have hh' := congrArg Finset.card hh
  rw [print_card hi,fan,fan,inc_singleton,inc_singleton] at hh'
  exact hh'

lemma deg_add_inter (A B : Family α) (x : α) :
    deg (A ∪ B) x + deg (A ∩ B) x = deg A x + deg B x := by
  have hu : fan (A ∪ B) x = fan A x ∪ fan B x := by
    ext; simp only [mem_fan,Finset.mem_union]; tauto
  have hi : fan (A ∩ B) x = fan A x ∩ fan B x := by
    ext; simp only [mem_fan,Finset.mem_inter]; tauto
  have ht := Finset.card_union_add_card_inter (fan A x) (fan B x)
  rw [←hu,←hi] at ht
  simp only [fan,inc_singleton] at ht
  exact ht

end Liu757

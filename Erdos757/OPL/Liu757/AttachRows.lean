module

public import OPL.Liu757.Squeeze

@[expose] public section

/-!
# Finishing one or two rows by lifting low independent vertices
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


variable {β : Type*} [DecidableEq β] {R₀ T₀ : Family β} {s₀ : Finset β} {φ : β → α}


lemma print_comp {γ : Type*} [DecidableEq γ] (f : γ → β) (g : β → α)
    (D : Family γ) : printRows g (printRows f D) = printRows (g ∘ f) D := by
  unfold printRows
  rw [Finset.image_image]
  congr 1
  funext e
  exact Finset.image_image ..

lemma del_print (hi : Function.Injective φ) (R : Family β) (i : β) :
    del (printRows φ R) {φ i} = printRows φ (del R {i}) := by
  ext e
  constructor
  · intro he
    obtain ⟨he,hn⟩ := mem_del.mp he
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp he
    refine Finset.mem_image_of_mem _ (mem_del.mpr ⟨hs,?_⟩)
    simp [Finset.mem_image,hi.eq_iff] at hn ⊢
    exact hn
  intro he
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hs,hn⟩ := mem_del.mp hs
  refine mem_del.mpr ⟨Finset.mem_image_of_mem _ hs,?_⟩
  simp [Finset.mem_image,hi.eq_iff] at hn ⊢
  exact hn

def loose (R : Family β) (k : ℕ) :=
  ((verts R).powersetCard k).filter fun s =>
    (∀ x ∈ s, deg R x = 2) ∧ (∀ e ∈ R, (s ∩ e).card ≤ 1)

def testShape (D : Family β) : Prop :=
  (∀ x ∈ verts D, 2 ≤ deg D x) ∧
    (D.card = 6 → ∀ e ∈ D, ∃ x ∈ e, deg D x = 3)

instance (D : Family β) : Decidable (testShape D) := by unfold testShape;infer_instance

def meetPair (R : Family β) (s t : Finset β) : Family (Option β) :=
  insert (insert none (s.image some)) (insert (insert none (t.image some)) (printRows some R))

def permits (R : Family β) (s t : Finset β) : Prop :=
  Disjoint s t ∧ ∃ i ∈ verts R, i ∉ s ∧ i ∉ t ∧ deg R i = 2 ∧
    testShape (del (meetPair R s t) {some i})

instance (R : Family β) (s t : Finset β) : Decidable (permits R s t) := by
  unfold permits; infer_instance

lemma Avatar.shape (h : Avatar (printRows φ R₀)) (hi : Function.Injective φ) :
    testShape R₀ := by
  have hd : ∀ i ∈ verts R₀, 2 ≤ deg R₀ i ∧ deg R₀ i ≤ 3 := by
    intro i hi'
    have := h.degree (x:=φ i) (by rw [verts_print];exact Finset.mem_image_of_mem _ hi')
    rwa [print_deg hi] at this
  refine ⟨fun i hi' => (hd i hi').1,?_⟩
  intro hc s hs
  by_contra! hn
  have hm := (h.rail (Finset.mem_image_of_mem (Finset.image φ) hs) (by
    intro x hx
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hx
    rw [print_deg hi]
    have := hd i (subset_verts hs hi')
    have := hn i hi'
    omega)).1
  rw [print_card hi,hc] at hm;omega

lemma Feud.loose (h : Feud O E Q Z (printRows φ R₀) B) (hi : Function.Injective φ)
    (he : e ∈ B \ printRows φ R₀) (hs : s₀.image φ ⊆ e) (hv : s₀ ⊆ verts R₀)
    (hk : s₀.card = k) : s₀ ∈ Liu757.loose R₀ k := by
  obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp he
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hv,hk⟩,?_,?_⟩
  · intro i hi'
    have hm : φ i ∈ verts (printRows φ R₀) := by
      rw [verts_print];exact Finset.mem_image_of_mem _ (hv hi')
    have hc := h.cubic (verts_mono Finset.subset_union_left hm)
    have hl := h.left.degree hm
    have hd := deg_split (show printRows φ R₀ ⊆ _ ∪ B from Finset.subset_union_left) (φ i)
    have hne := deg_pos (subset_verts (Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_right (printRows φ R₀) hb,hn⟩) (hs (Finset.mem_image_of_mem _ hi')))
    rw [print_deg hi] at hl hd
    omega
  intro g hg
  have hh := Finset.mem_image_of_mem (Finset.image φ) hg
  have hl := h.lin.linear _ (h.right.sub hb) _ (h.left.sub hh) (fun ht => hn (ht.symm ▸ hh))
  have hm : (s₀ ∩ g).image φ ⊆ e ∩ g.image φ :=
    Finset.subset_inter ((Finset.image_subset_image Finset.inter_subset_left).trans hs)
      (Finset.image_subset_image Finset.inter_subset_right)
  have hc := Finset.card_le_card hm
  rw [Finset.card_image_of_injective _ hi] at hc
  exact hc.trans hl

end Liu757

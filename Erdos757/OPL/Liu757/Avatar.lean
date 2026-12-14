module

public import OPL.Liu757.PrintRows

@[expose] public section

/-!
# Local certificates for F and Q and their proper subfamilies
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


variable {β : Type*} [DecidableEq β] {R₀ T₀ : Family β} {s₀ : Finset β} {φ : β → α}


def Avatar (A : Family α) : Prop :=
  (∃ φ : Fin 7 → α, Function.Injective φ ∧ A = printRows φ f7) ∨
  (∃ φ : Fin 8 → α, Function.Injective φ ∧ A = printRows φ q8)

def Profile (A : Family α) : Prop :=
  5 ≤ A.card ∧ A.card ≤ 6 ∧ (verts A).card = A.card + 2 ∧
  (∀ x ∈ verts A, 2 ≤ deg A x ∧ deg A x ≤ 3) ∧
  (∀ e ∈ A, (∀ x ∈ e, deg A x = 2) → A.card = 5 ∧ 4 ≤ (Inc A e).card) ∧
  (∀ D ∈ A.powerset, D.card < A.card → 2 ≤ D.card → D.card + 3 ≤ (verts D).card) ∧
  (∀ D ∈ A.powerset, 2 ≤ D.card → D.card ≤ 3 → (verts D).card ≤ D.card + 3 →
    (∀ x ∈ verts D, deg A x = 3 → 2 ≤ deg D x) →
    (D.card = 2 ∧ ∃ x ∈ verts D, deg D x = 2 ∧ deg A x = 3) ∨
    (D.card = 3 ∧ A.card = 5))

set_option synthInstance.maxSize 4096

instance (A : Family α) : Decidable (Profile A) := by
  unfold Profile
  infer_instance

set_option maxHeartbeats 3000000 in
lemma profileF : Profile f7 := by decide +kernel
set_option maxHeartbeats 3000000 in
lemma profileQ : Profile q8 := by decide +kernel

lemma Avatar.source (h : Avatar A) :
    ∃ n : ℕ, ∃ R : Family (Fin n), ∃ φ : Fin n → α, Function.Injective φ ∧
      A = printRows φ R ∧ Profile R := by
  rcases h with ⟨φ,hi,he⟩|⟨φ,hi,he⟩
  · exact ⟨7,f7,φ,hi,he,profileF⟩
  exact ⟨8,q8,φ,hi,he,profileQ⟩

namespace Avatar
variable (h : Avatar A)
include h

lemma size : 5 ≤ A.card ∧ A.card ≤ 6 ∧ (verts A).card = A.card + 2 := by
  obtain ⟨n,R,φ,hi,rfl,ho,ht,hv,_⟩ := h.source
  rw [print_card hi,print_size hi]
  exact ⟨ho,ht,hv⟩

lemma degree (hx : x ∈ verts A) : 2 ≤ deg A x ∧ deg A x ≤ 3 := by
  obtain ⟨n,R,φ,hi,rfl,_,_,_,ht,_⟩ := h.source
  rw [verts_print] at hx
  obtain ⟨i,hj,rfl⟩ := Finset.mem_image.mp hx
  rw [print_deg hi]
  exact ht i hj

lemma proper (hs : D ⊂ A) (hd : 2 ≤ D.card) : D.card + 3 ≤ (verts D).card := by
  obtain ⟨n,R,φ,hi,rfl,_,_,_,_,_,hp,_⟩ := h.source
  obtain ⟨B,hb,rfl⟩ := print_pre hs.1
  have := Finset.card_lt_card hs
  rw [print_card hi,print_card hi] at this
  rw [print_card hi] at hd ⊢
  rw [print_size hi]
  exact hp B (Finset.mem_powerset.mpr hb) this hd

lemma rail (he : e ∈ A) (hd : ∀ x ∈ e, deg A x = 2) :
    A.card = 5 ∧ 4 ≤ (Inc A e).card := by
  obtain ⟨n,R,φ,hi,rfl,_,_,_,_,hp,_⟩ := h.source
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hc,hc'⟩ := hp _ hg (by
    intro i hj
    have ht := hd _ (Finset.mem_image_of_mem φ hj)
    rwa [print_deg hi] at ht)
  refine ⟨(print_card hi _).trans hc,?_⟩
  have hs : printRows φ (Inc R g) ⊆ Inc (printRows φ R) (g.image φ) := by
    intro f hf
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨ht,hn⟩ := mem_inc.mp ht
    obtain ⟨i,hi,hi'⟩ := Finset.not_disjoint_iff.mp hn
    exact mem_inc.mpr ⟨Finset.mem_image_of_mem _ ht,Finset.not_disjoint_iff.mpr
      ⟨φ i,Finset.mem_image_of_mem _ hi,Finset.mem_image_of_mem _ hi'⟩⟩
  exact (hc'.trans (print_card hi _).symm.le).trans (Finset.card_le_card hs)

lemma short (hs : D ⊆ A) (lo : 2 ≤ D.card) (hi' : D.card ≤ 3)
    (hh : (verts D).card ≤ D.card + 3)
    (hd : ∀ x ∈ verts D, deg A x = 3 → 2 ≤ deg D x) :
    (D.card = 2 ∧ ∃ x ∈ verts D, deg D x = 2 ∧ deg A x = 3) ∨
    (D.card = 3 ∧ A.card = 5) := by
  obtain ⟨n,R,φ,hi,rfl,_,_,_,_,_,_,hp⟩ := h.source
  obtain ⟨B,hb,rfl⟩ := print_pre hs
  simp only [print_size hi, print_card hi] at lo hi' hh ⊢
  rcases hp B (Finset.mem_powerset.mpr hb) lo hi' hh (by
    intro i hj he
    have hm := hd (φ i) (by rw [verts_print]; exact Finset.mem_image_of_mem _ hj)
    rw [print_deg hi,print_deg hi] at hm
    exact hm he) with ⟨hb',i,hi',he,h3⟩|hcase
  · refine Or.inl ⟨hb',φ i,?_,?_⟩
    · rw [verts_print]; exact Finset.mem_image_of_mem _ hi'
    rw [print_deg hi,print_deg hi]
    exact ⟨he,h3⟩
  exact Or.inr hcase

end Avatar
end Liu757

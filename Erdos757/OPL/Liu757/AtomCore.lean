module

public import OPL.Liu757.Splint

@[expose] public section

/-!
# A connected replacement for one marked triple
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


lemma Joined.supplant {M : Family α} (h : Joined E) (hA : Joined A)
    (hx : x ∈ U) (hu : U ∈ E) (hv : U ⊆ verts A) (hc : Clean M) (hm : M = E.erase U ∪ A) : Joined M := by
  intro F hs hn hne hd
  let p := fun j => j ∈ verts F
  have hm' : ∀ e ∈ M, ∀ i ∈ e, p i → ∀ j ∈ e, p j := by
    intro e he i hi hp j hj
    by_cases he' : e ∈ F
    · exact subset_verts he' hj
    exact False.elim (Finset.disjoint_left.mp hd hp
      (subset_verts (Finset.mem_sdiff.mpr ⟨he,he'⟩) hi))
  have ia : A ⊆ M := by rw [hm]; exact Finset.subset_union_right
  have ib : E.erase U ⊆ M := by rw [hm];exact Finset.subset_union_left
  have ha : ∀ i ∈ verts A, ∀ j ∈ verts A, p i → p j :=
    fun i hi j hj => hA.spread p hi hj (fun _ he => hm' _ (ia he))
  have he : ∀ i ∈ verts E, ∀ j ∈ verts E, p i → p j := by
    refine fun i hi j hj => h.spread p hi hj ?_
    intro e he u hu hp v hv'
    by_cases h0 : e = U
    · subst e; exact ha _ (hv hu) _ (hv hv') hp
    exact hm' _ (ib (Finset.mem_erase.mpr ⟨h0,he⟩)) u hu hp v hv'
  have hrel : ∀ i ∈ verts M, p i ↔ p x := by
    intro i hi
    obtain ⟨e,hf,ht⟩ := mem_verts.mp hi
    rw [hm] at hf
    rcases Finset.mem_union.mp hf with hb|hb
    · have hu' := subset_verts (Finset.mem_erase.mp hb).2 ht
      exact ⟨he i hu' x (subset_verts hu hx),he x (subset_verts hu hx) i hu'⟩
    exact ⟨ha i (subset_verts hb ht) x (hv hx),ha x (hv hx) i (subset_verts hb ht)⟩
  obtain ⟨e,he₁⟩ := hn
  obtain ⟨f,hf⟩ := hne
  have clean := hc
  obtain ⟨u,hu⟩ := clean e (hs he₁)
  obtain ⟨v,hv⟩ := clean f (Finset.mem_sdiff.mp hf).1
  have hp := (hrel u (subset_verts (hs he₁) hu)).mp (subset_verts he₁ hu)
  exact Finset.disjoint_left.mp hd ((hrel _ (subset_verts (Finset.mem_sdiff.mp hf).1 hv)).mpr hp)
    (subset_verts hf hv)

lemma joined_triangle (h₁ : x ∈ e) (h₂ : x ∈ f)
    (h₃ : y ∈ f) (h₄ : y ∈ g) (h₅ : z ∈ g) (h₆ : z ∈ e) : Joined {e,f,g} := by
  intro D hs hn hne hd
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,hb⟩ := hne
  have hu := hs ha
  have hv := (Finset.mem_sdiff.mp hb).1
  have bad {i} (hi : i ∈ a) (hi' : i ∈ b) : False :=
    Finset.disjoint_left.mp hd (subset_verts ha hi) (subset_verts hb hi')
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
    first | exact bad h₁ h₁ | exact bad h₁ h₂ | exact bad h₆ h₅ |
      exact bad h₂ h₁ | exact bad h₂ h₂ | exact bad h₃ h₄ | exact bad h₅ h₆ |
      exact bad h₄ h₃ | exact bad h₅ h₅

end Liu757

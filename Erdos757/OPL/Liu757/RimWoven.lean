module

public import OPL.Liu757.RimWeb

@[expose] public section

/-!
# The seed closure holds for each actual witness, allowing one step from either endpoint pair
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


variable {β : Type*} [DecidableEq β] {R₀ : Family β} {φ : β → α}

lemma Web.fromImage {S T : Finset β} (h : Web S T R₀) (hi : Function.Injective φ) :
    Web (S.image φ) (T.image φ) (printRows φ R₀) := by
  obtain ⟨hall,e,he,hs,hclose⟩ := h
  constructor
  · intro i hx
    rw [verts_print] at hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    rcases hall j hj with hj|⟨g,hg,hj,hn⟩
    · exact .inl (Finset.mem_image_of_mem _ hj)
    exact .inr ⟨g.image φ,Finset.mem_image_of_mem _ hg,Finset.mem_image_of_mem _ hj,actualOverlap φ hn⟩
  refine ⟨e.image φ,Finset.mem_image_of_mem _ he,actualOverlap φ hs,?_⟩
  intro H hh hh'
  obtain ⟨D,hd,rfl⟩ := print_pre (Finset.mem_powerset.mp hh)
  obtain ⟨l,hl,heq⟩ := Finset.mem_image.mp hh'
  have hem : e ∈ D := Finset.image_injective hi heq ▸ hl
  rcases hclose _ (Finset.mem_powerset.mpr hd) hem with ht|⟨g,hg,hg',i,hi',hD,hs',hstep⟩
  · rw [verts_print]
    exact .inl (Finset.image_subset_image ht)
  have hn {j : β} (hj : j ∉ S) : φ j ∉ S.image φ := by
    intro h
    obtain ⟨k,hk,hh⟩ := Finset.mem_image.mp h
    exact hj (hi hh ▸ hk)
  refine .inr ⟨g.image φ,Finset.mem_image_of_mem _ hg,?_,φ i,Finset.mem_image_of_mem _ hi',
    ?_,hn hs',?_⟩
  · intro hx
    obtain ⟨k,hk,hh⟩ := Finset.mem_image.mp hx
    exact hg' (Finset.image_injective hi hh ▸ hk)
  · rw [verts_print];exact Finset.mem_image_of_mem _ hD
  rcases hstep with hmeet|⟨j,hj,hD',hj',hne⟩
  · exact .inl (actualOverlap φ hmeet)
  rw [verts_print]
  exact .inr ⟨φ j,Finset.mem_image_of_mem _ hj,Finset.mem_image_of_mem _ hD',hn hj',hi.ne hne⟩

lemma Avatar.web (h : Avatar D) (hz : deg D z = 2)
    (hu : insert z U ∈ D) (hv : insert z V ∈ D) (ha : z ∉ U) (hb : z ∉ V)
    (hne : U ≠ V) (hs : del D {z} ⊆ B) :
    ∃ F ⊆ B, Web U V F := by
  have hh : ∃ n, ∃ R : Family (Fin n), ∃ ψ : Fin n → α, Function.Injective ψ ∧
      D = printRows ψ R ∧ RimWeb R := by
    rcases h with ⟨ψ,hi,he⟩|⟨ψ,hi,he⟩
    · exact ⟨7,f7,ψ,hi,he,f7_web⟩
    exact ⟨8,q8,ψ,hi,he,q8_web⟩
  obtain ⟨n,R,ψ,hi,rfl,ht⟩ := hh
  have hloc := subset_verts hu (Finset.mem_insert_self ..)
  rw [verts_print] at hloc
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hloc
  rw [print_deg hi] at hz
  obtain ⟨C,hC,he⟩ := Finset.mem_image.mp hu
  obtain ⟨D,hD,hf⟩ := Finset.mem_image.mp hv
  have ha' : j ∈ C := by
    have h : ψ j ∈ C.image ψ := by rw [he];exact Finset.mem_insert_self ..
    simpa only [Finset.mem_image,hi.eq_iff,exists_eq_right] using h
  have hb' : j ∈ D := by
    have h : ψ j ∈ D.image ψ := by rw [hf];exact Finset.mem_insert_self ..
    simpa only [Finset.mem_image,hi.eq_iff,exists_eq_right] using h
  have hu' : (C.erase j).image ψ = U := by
    rw [Finset.image_erase hi,he,Finset.erase_insert ha]
  have hv' : (D.erase j).image ψ = V := by
    rw [Finset.image_erase hi,hf,Finset.erase_insert hb]
  have heq : C ≠ D := by rintro rfl;exact hne (hu'.symm.trans hv')
  have hs' : printRows ψ (del R {j}) ⊆ B := by
    intro g hg
    obtain ⟨e,hh,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hm,hd⟩ := mem_del.mp hh
    apply hs
    refine mem_del.mpr ⟨Finset.mem_image_of_mem _ hm,?_⟩
    simpa only [Finset.disjoint_singleton_right,Finset.mem_image,hi.eq_iff,exists_eq_right] using hd
  rw [← hu',← hv']
  exact ⟨_,hs',Web.fromImage (ht j hj hz C hC ha' D hD hb' heq) hi⟩

lemma Wave.web (h : Wave B U V) (hr : 2 < railRank B (U ∪ V)) :
    ∃ F ⊆ B, Web U V F := by
  obtain ⟨D,z,ha,hz,hu,hv,hx,hy,hn,hs⟩ := h.resolve_left (not_le.mpr hr)
  exact ha.web hz hu hv hx hy hn hs
end Liu757

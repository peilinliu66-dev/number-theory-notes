module

public import OPL.Liu757.RimPaths

@[expose] public section

/-!
# Lifting every local path to the original actors
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


variable {β : Type*} [DecidableEq β] {R₀ : Family β} {φ : β → α}

lemma actualOverlap {s t : Finset β} (φ : β → α) (h : ¬Disjoint s t) :
    ¬Disjoint (s.image φ) (t.image φ) := by
  obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp h
  exact Finset.not_disjoint_iff.mpr ⟨φ i,Finset.mem_image_of_mem _ hi,Finset.mem_image_of_mem _ hj⟩

lemma Paths.lift {S T : Finset β} (h : Paths S T R₀) (hi : Function.Injective φ)
    (hf : Jumper B (S.image φ) (T.image φ) (printRows φ R₀))
    (hb : Jumper B (T.image φ) (S.image φ) (printRows φ R₀)) :
    Runway B (S.image φ) (T.image φ) (printRows φ R₀) := by
  refine ⟨hf,hb,?_,?_⟩
  · obtain ⟨f,hf,g,hg,hfg,h1,h2⟩ := h.1
    exact ⟨f.image φ,Finset.mem_image_of_mem _ hf,g.image φ,Finset.mem_image_of_mem _ hg,
      (Finset.image_injective hi).ne hfg,
      ⟨actualOverlap φ h1.1,actualOverlap φ h1.2⟩,⟨actualOverlap φ h2.1,actualOverlap φ h2.2⟩⟩
  intro i hx e hne
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨c,hc,he,hr⟩ : ∃ c ∈ insert ∅ R₀, j ∉ c ∧ ∀ r ∈ R₀, r ≠ c → r.image φ ≠ e := by
    by_cases hs : e ∈ printRows φ R₀
    · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hs
      exact ⟨c,Finset.mem_insert_of_mem hc,fun hx => hne (Finset.mem_image_of_mem _ hx),
        fun _ _ hh => (Finset.image_injective hi).ne hh⟩
    exact ⟨∅,Finset.mem_insert_self ..,by simp,fun r hh _ hz => hs (hz ▸ Finset.mem_image_of_mem _ hh)⟩
  obtain ⟨a,ha,ha',hja,b,hb,hb',hab,hbt⟩ := h.2 j hj c hc he
  exact ⟨a.image φ,Finset.mem_image_of_mem _ ha,hr _ ha ha',Finset.mem_image_of_mem _ hja,
    b.image φ,Finset.mem_image_of_mem _ hb,hr _ hb hb',actualOverlap φ hab,actualOverlap φ hbt⟩

lemma Avatar.runway (h : Avatar D) (hz : deg D z = 2)
    (hu : insert z U ∈ D) (hv : insert z V ∈ D) (ha : z ∉ U) (hb : z ∉ V)
    (hne : U ≠ V) (hs : del D {z} ⊆ B) :
    ∃ F, Runway B U V F := by
  have hh : ∃ n, ∃ R : Family (Fin n), ∃ ψ : Fin n → α, Function.Injective ψ ∧
      D = printRows ψ R ∧ RimJumps R ∧ RimPaths R := by
    rcases h with ⟨ψ,hi,he⟩|⟨ψ,hi,he⟩
    · exact ⟨7,f7,ψ,hi,he,f7_jumps,f7_paths⟩
    exact ⟨8,q8,ψ,hi,he,q8_jumps,q8_paths⟩
  obtain ⟨n,R,ψ,hi,rfl,ht,hpath⟩ := hh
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
  exact ⟨_,Paths.lift (hpath j hj hz C hC ha' D hD hb' heq) hi (Rail.expose (ht j hj hz C hC ha' D hD hb' heq) hi hs')
    (Rail.expose (ht j hj hz D hD hb' C hC ha' (Ne.symm heq)) hi hs')⟩

lemma Wave.runway (h : Wave B U V) (hr : 2 < railRank B (U ∪ V)) :
    ∃ F, Runway B U V F := by
  obtain ⟨D,z,ha,hz,hu,hv,hx,hy,hn,hs⟩ := h.resolve_left (not_le.mpr hr)
  exact ha.runway hz hu hv hx hy hn hs
end Liu757


module

public import OPL.Liu757.NoFeud

@[expose] public section

/-!
# All rim points become cubic as soon as there is one arm
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


variable {β : Type*} [DecidableEq β] {R₀ T₀ : Family β} {s₀ : Finset β} {φ : β → α}


lemma ends_print (hi : Function.Injective φ) (D : Family β) :
    endsC (printRows φ D) = (endsC D).image φ := by
  ext x
  constructor
  · intro hx
    obtain ⟨hv,hd⟩ := mem_endsC.mp hx
    rw [verts_print] at hv
    obtain ⟨i,hm,rfl⟩ := Finset.mem_image.mp hv
    rw [print_deg hi] at hd
    exact Finset.mem_image_of_mem _ (mem_endsC.mpr ⟨hm,hd⟩)
  intro hx
  obtain ⟨i,hm,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hv,hd⟩ := mem_endsC.mp hm
  exact mem_endsC.mpr ⟨by rw [verts_print];exact Finset.mem_image_of_mem _ hv,
    by rw [print_deg hi];exact hd⟩

def RimConnected (A : Family α) : Prop :=
  ∀ V ∈ (endsC A).powerset, V.Nonempty → V ≠ endsC A →
    ∃ e ∈ A, ∃ x ∈ V, ∃ y ∈ endsC A, x ∈ e ∧ y ∈ e ∧ y ∉ V

instance (A : Family α) : Decidable (RimConnected A) := by unfold RimConnected;infer_instance

lemma connects_image (h : RimConnected R₀) (hi : Function.Injective φ) :
    RimConnected (printRows φ R₀) := by
  unfold RimConnected
  rw [ends_print hi]
  intro V hv he hne
  obtain ⟨s,hs,rfl⟩ := name_pre (Finset.mem_powerset.mp hv)
  obtain ⟨e,he,x,hx,y,hy,h1,h2,hn⟩ := h _ (Finset.mem_powerset.mpr hs)
    (Finset.image_nonempty.mp he) (fun hh => hne (hh ▸ rfl))
  refine ⟨_,Finset.mem_image_of_mem (Finset.image φ) he,_,Finset.mem_image_of_mem φ hx,
    _,Finset.mem_image_of_mem φ hy,Finset.mem_image_of_mem _ h1,Finset.mem_image_of_mem _ h2,?_⟩
  simpa [Finset.mem_image,hi.eq_iff] using hn

lemma Figure.connects (h : Figure O E A) : RimConnected A := by
  rcases h.toAvatar with ⟨φ,hi,rfl⟩|⟨φ,hi,rfl⟩
  · exact connects_image (by decide +kernel) hi
  exact connects_image (by decide +kernel) hi

lemma Figure.planted (h : Figure O E A) (hx : x ∈ endsC A) : Planted E x A := by
  rcases h.toAvatar with ⟨φ,hi,rfl⟩|⟨φ,hi,rfl⟩
  · rw [ends_print hi] at hx
    obtain ⟨i,hj,rfl⟩ := Finset.mem_image.mp hx
    have hne : i ≠ 0 := fun he => (by decide +kernel : (0:Fin 7) ∉ endsC f7) (he ▸ hj)
    exact f7_planted hi h.inside i hne
  rw [ends_print hi] at hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact q8_planted hi h.inside i

structure Wheel (O E Q : Family α) (Z : Finset α) (A : Family α) : Prop extends Glow O E Q Z where
  base : Figure O E A
  guarded : Guarded O E A
  extra : A ≠ E

namespace Wheel
variable (h : Wheel O E Q Z A)
include h

lemma limited (hx : x ∈ verts A) : deg E x ≤ 3 :=
  h.small (verts_mono h.base.inside hx) (h.guarded _ hx)

lemma rim (he : e ∈ E \ A) (hx : x ∈ e) (ha : x ∈ verts A) :
    x ∈ endsC A ∧ deg E x = 3 := by
  have := h.base.degree ha
  have := deg_split h.base.inside x
  have := h.limited ha
  have := deg_pos (subset_verts he hx)
  exact ⟨mem_endsC.mpr ⟨ha,by omega⟩,by omega⟩

lemma first : ∃ x ∈ endsC A, deg E x = 3 := by
  have hm : (E \ A).Nonempty := by
    by_contra hn
    exact h.extra (Finset.Subset.antisymm h.base.inside (Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.not_nonempty_iff_eq_empty.mp hn)))
  have hn : A.Nonempty := Finset.card_pos.mp (by have := h.base.size;omega)
  obtain ⟨x,hx,he⟩ := Finset.not_disjoint_iff.mp (h.piece.joined A h.base.inside hn hm)
  obtain ⟨e,he,hy⟩ := mem_verts.mp he
  exact ⟨x,h.rim he hy hx⟩

lemma at_rim (hx : x ∈ endsC A) (hd : deg E x = 3) : Calmed O E Q Z x :=
  (h.wick hd (h.guarded _ (mem_endsC.mp hx).1) (h.base.planted hx)).calm
    (h.base.planted hx) h.base.sub h.guarded (.inl (by have := h.base.size;omega))

lemma full (hx : x ∈ verts A) : deg E x = 3 := by
  by_cases hmid : deg A x = 3
  · exact (h.limited hx).antisymm (hmid.ge.trans (deg_subset h.base.inside x))
  have hv : x ∈ endsC A := mem_endsC.mpr ⟨hx,by have := h.base.degree hx;omega⟩
  let S := (endsC A).filter (fun y => deg E y = 3)
  have hh : S.Nonempty := by
    obtain ⟨y,hy,hd⟩ := h.first
    exact ⟨y,Finset.mem_filter.mpr ⟨hy,hd⟩⟩
  by_cases heq : S = endsC A
  · exact (Finset.mem_filter.mp (heq.symm ▸ hv : x ∈ S)).2
  obtain ⟨e,he,i,hi,j,hj,hie,hje,hn⟩ := h.base.connects S
    (Finset.mem_powerset.mpr (Finset.filter_subset ..)) hh heq
  have ne : j ≠ i := fun he => hn (he ▸ hi)
  obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hi
  have ht := (h.at_rim hi hd).away (mem_fan.mpr ⟨h.base.inside he,hie⟩) hje ne
  exact False.elim (hn (Finset.mem_filter.mpr
    ⟨hj,(h.limited (mem_endsC.mp hj).1).antisymm ht⟩))

lemma calm (hx : x ∈ endsC A) : Calmed O E Q Z x :=
  h.at_rim hx (h.full (mem_endsC.mp hx).1)

lemma stem (hx : x ∈ endsC A) : ∃ e, Pendant (E \ A) e x := by
  obtain ⟨ha,hd⟩ := mem_endsC.mp hx
  have := deg_split h.base.inside x
  have := h.full ha
  exact pendant_iff.mpr (by omega)

lemma saving (hx : x ∈ endsC A) (he : e ∈ E) (hn : x ∉ e) :
    ∃ T, Minimum (E.erase e) T ∧ T.card + 1 = τ E ∧ Disjoint T e ∧ x ∈ T := by
  have hc := h.calm hx
  have hs : e ∈ del E {x} := mem_del.mpr ⟨he,Finset.disjoint_singleton_right.mpr hn⟩
  obtain ⟨T,ht,hd,hh⟩ := hc.unit.crit.saving hc.unit.clean hs
  have hm : IsTransversal (E.erase e) (insert x T) := by
    intro f hf
    obtain ⟨hne,hf⟩ := Finset.mem_erase.mp hf
    by_cases hx : x ∈ f
    · exact ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_insert_self ..⟩⟩
    obtain ⟨y,hy⟩ := ht.1 _ (Finset.mem_erase.mpr
      ⟨hne,mem_del.mpr ⟨hf,Finset.disjoint_singleton_right.mpr hx⟩⟩)
    exact ⟨y,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
      Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).2⟩⟩
  have hcost := h.piece.crit.save h.piece.clean he
  have hall := h.piece.crit.save h.piece.clean he
  obtain ⟨f,hf⟩ := h.stem hx
  have hle := h.piece.clean.tau_mono (Finset.erase_subset f E)
  have hf' := (Finset.mem_sdiff.mp hf.edge).1
  have hle' := h.piece.crit _ hf'
  have hg : del E {x} ⊆ E.erase f := by
    intro g hg
    obtain ⟨hg,hn⟩ := mem_del.mp hg
    exact Finset.mem_erase.mpr ⟨fun hq => Finset.disjoint_singleton_right.mp hn (hq.symm ▸ hf.tip),hg⟩
  have hl := (h.piece.clean.mono (Finset.erase_subset f E)).tau_mono hg
  have hs' : (insert x T).card = τ (E.erase e) :=
    le_antisymm (by have := Finset.card_insert_le x T;omega) (tau_le hm)
  exact ⟨_,⟨hm,hs'⟩,by omega,Finset.disjoint_insert_left.mpr ⟨hn,hh⟩,Finset.mem_insert_self ..⟩

end Wheel
end Liu757

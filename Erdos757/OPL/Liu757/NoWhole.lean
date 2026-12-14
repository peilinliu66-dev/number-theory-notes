module

public import OPL.Liu757.Unroll

@[expose] public section

/-!
# The new mark never gives the whole five-edge obstruction
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


namespace Dart
open Folds
variable (h : Dart O E e x y z f g T) {ρ : Fin 7 → α} {t : Finset (Fin 7)}
include h

lemma reframe (hi : Function.Injective ρ) (ht : t ∈ f7) (he : T = t.image ρ)
    (hd : del E e = printRows ρ (f7.erase t)) :
    ∃ a : Frame α, a.rows = insert f (insert g (del E e)) ∧ a.int = verts (del E e) := by
  have hv : verts (del E e) = Finset.univ.image ρ := by
    rw [hd,verts_print,(Folds.sizes t ht).2.2]
  have hu := (h.exactly hi ht he hd).trans he
  obtain ⟨i,hi',hf⟩ := arm_name hi ht (show f.erase y ⊆ t.image ρ from
    hu ▸ (Finset.subset_union_left : f.erase y ⊆ sleeve f g y z)) h.left.two
  obtain ⟨j,hj,hg⟩ := arm_name hi ht (show g.erase z ⊆ t.image ρ from
    hu ▸ (Finset.subset_union_right : g.erase z ⊆ sleeve f g y z)) h.right.two
  have hn : i ≠ j := by
    rintro rfl
    have hc := h.three
    rw [sleeve,←hg.trans hf.symm,Finset.union_idempotent,h.right.two] at hc
    omega
  obtain ⟨l,σ,hσ,hs,hl⟩ := branches_block ht hi' hj hn
  have hne : ∀ i, ∀ w ∈ e, ρ i ≠ w := by
    intro i w hw hh
    apply Finset.disjoint_left.mp (verts_del_disjoint E e) _ hw
    rw [hv,←hh];exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hρ := inj7 hi (fun i => hne i y h.root) (fun i => hne i z h.flip.root) h.yz
  refine ⟨⟨l,extend7 ρ y z ∘ σ,hρ.comp hσ⟩,?_,?_⟩
  · change printRows (extend7 ρ y z ∘ σ) (Block.base l) = _
    rw [← print_comp,hs,branches]
    simp only [printRows,Finset.image_insert,yes7,yes8,Finset.image_image,extinc,
      ←hf,←hg,Finset.insert_erase h.left.side.tip,Finset.insert_erase h.right.side.tip]
    rw [hd]
    have hh := print_comp inc7 (extend7 ρ y z) (f7.erase t)
    rw [extinc] at hh
    simpa only [printRows,Finset.image_image] using congrArg (fun D => insert f (insert g D)) hh
  change Block.interior.image (extend7 ρ y z ∘ σ) = _
  rw [← Finset.image_image,hl,Finset.image_image,extinc,hv]

lemma original_base (ha : a.rows = insert f (insert g (del E e)))
    (hv : a.int = verts (del E e)) (ho : del E e ⊆ O) : False := by
  have hb : a.On O E := by
    intro W hw
    rw [ha] at hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact h.left.regular'
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact h.right.regular'
    exact Finset.mem_inter.mpr ⟨del_subset _ _ hw,ho hw⟩
  have hs : pos E a.int ⊆ pos a.rows a.int := by
    intro p hp
    obtain ⟨he,hi,hj⟩ := mem_pos.mp hp
    refine mem_pos.mpr ⟨?_,hi,hj⟩
    rw [ha]
    by_cases hd : Disjoint p.1 e
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_del.mpr ⟨he,hd⟩))
    have hi' := mem_inc.mpr ⟨he,hd⟩
    rw [h.inc] at hi'
    rcases Finset.mem_insert.mp hi' with heq|hh
    · exact False.elim (Finset.disjoint_left.mp (verts_del_disjoint E e)
        (hv ▸ hi) (heq ▸ hj))
    rcases Finset.mem_insert.mp hh with h1|h2
    · exact Finset.mem_insert.mpr (.inl h1)
    exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp h2)))
  have := (h.fail.strict hb.fits).trans (Finset.card_le_card hs)
  rw [a.sixteen] at this
  omega

lemma proper_f (hi : Function.Injective ρ)
    (hs : embeds f7 ρ ((del E e ∪ {T}) ∩ insert T (O ∩ del E e))) :
    printRows ρ f7 ≠ del E e ∪ {T} := by
  intro hq
  have hm : T ∈ printRows ρ f7 := by rw [hq];simp
  obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hm
  have hd : del E e = printRows ρ (f7.erase t) := by
    ext I
    constructor
    · intro hI
      have hi' : I ∈ printRows ρ f7 := hq.symm ▸ Finset.mem_union_left _ hI
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi'
      exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
        ⟨by rintro rfl;exact h.fresh (he ▸ hI),ha⟩)
    intro hI
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨hne,ha⟩ := Finset.mem_erase.mp ha
    have hia : a.image ρ ∈ del E e ∪ {T} := hq ▸ Finset.mem_image_of_mem (Finset.image ρ) ha
    exact (Finset.mem_union.mp hia).resolve_right (fun heq =>
      hne (Finset.image_injective hi ((Finset.mem_singleton.mp heq).trans he.symm)))
  have ho : del E e ⊆ O := by
    intro I hI
    have hI' : I ∈ printRows ρ f7 := hq.symm ▸ Finset.mem_union_left _ hI
    exact (Finset.mem_inter.mp ((Finset.mem_insert.mp (Finset.mem_inter.mp (hs hI')).2).resolve_left
      (fun heq => h.fresh (heq ▸ hI)))).1
  obtain ⟨a,ha,hv⟩ := h.reframe hi ht he.symm hd
  exact h.original_base ha hv ho
end Dart
end Liu757

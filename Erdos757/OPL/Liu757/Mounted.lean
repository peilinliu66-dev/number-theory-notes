module

public import OPL.Liu757.JoinPoint
public import OPL.Liu757.PairCert

@[expose] public section

/-!
# The second copy is detected exactly by point deletion in the two-row extension
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


variable {β : Type*} [DecidableEq β] {R₀ T₀ : Family β} {s₀ : Finset β} {φ : β → α}


def freshLift (φ : β → α) (z : α) : Option β → α
  | none => z
  | some i => φ i

lemma lift_inj (hi : Function.Injective φ) (hn : ∀ i, z ≠ φ i) :
    Function.Injective (freshLift φ z) := by
  rintro (_|i) (_|j) h
  · rfl
  · exact False.elim (hn j h)
  · exact False.elim (hn i h.symm)
  exact congrArg some (hi h)

lemma lift_eq (φ : β → α) (z : α) (R : Family β) (s t : Finset β) :
    printRows (freshLift φ z) (meetPair R s t) =
    insert (insert z (s.image φ)) (insert (insert z (t.image φ)) (printRows φ R)) := by
  unfold meetPair
  rw [show ∀ e F, printRows (freshLift φ z) (insert e F) =
      insert (e.image (freshLift φ z)) (printRows (freshLift φ z) F)
      from fun _ _ => Finset.image_insert .., show ∀ e F, printRows (freshLift φ z) (insert e F) =
      insert (e.image (freshLift φ z)) (printRows (freshLift φ z) F)
      from fun _ _ => Finset.image_insert ..,print_comp]
  rw [Finset.image_insert,Finset.image_insert,Finset.image_image,Finset.image_image]
  rfl

lemma Feud.mount (h : Feud O E Q Z (printRows φ R₀) B) (hi : Function.Injective φ)
    (hfull : ∀ i, i ∈ verts R₀)
    (hc : (printRows φ R₀ ∪ B).card = (printRows φ R₀).card + 2)
    (hb : B.card = (printRows φ R₀).card) :
    ∃ ζ : Option β → α, Function.Injective ζ ∧
      ∃ s ∈ Liu757.loose R₀ 2, ∃ t ∈ Liu757.loose R₀ 2, permits R₀ s t ∧
        printRows φ R₀ ∪ B = printRows ζ (meetPair R₀ s t) := by
  obtain ⟨z,e,f,hn,he,hf,he',hf',hes,hfs,hd,heq⟩ := h.extend_names hc
  rw [verts_print] at hes hfs hn
  obtain ⟨s,hs,hse⟩ := name_pre hes
  obtain ⟨t,ht,htf⟩ := name_pre hfs
  have hζ := lift_inj hi (z:=z) (fun i he => hn (he.symm ▸ Finset.mem_image_of_mem φ (hfull i)))
  have hs' : s ∈ Liu757.loose R₀ 2 := h.loose hi he (hse ▸ Finset.erase_subset z e) hs (by
    have ht := congrArg Finset.card hse
    rw [Finset.card_erase_of_mem he',h.lin.card3 _ (h.right.sub (Finset.mem_sdiff.mp he).1),
      Finset.card_image_of_injective _ hi] at ht
    omega)
  have ht' : t ∈ Liu757.loose R₀ 2 := h.loose hi hf (htf ▸ Finset.erase_subset z f) ht (by
    have ht := congrArg Finset.card htf
    rw [Finset.card_erase_of_mem hf',h.lin.card3 _ (h.right.sub (Finset.mem_sdiff.mp hf).1),
      Finset.card_image_of_injective _ hi] at ht
    omega)
  have hmap : printRows φ R₀ ∪ B = printRows (freshLift φ z) (meetPair R₀ s t) := by
    rw [heq,lift_eq,←hse,←htf,Finset.insert_erase he',Finset.insert_erase hf']
  refine ⟨_,hζ,s,hs',t,ht',?_,hmap⟩
  rw [hse,htf] at hd
  obtain ⟨x,hx,hnb,_⟩ := h.flip.one_more (by rw [Finset.union_comm,hc,hb])
  obtain ⟨_,hx2,hdel⟩ := h.flip.fresh_degree (by rw [Finset.union_comm,hc,hb]) hx hnb
  rw [Finset.union_comm] at hdel
  rw [verts_print] at hx
  obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hx
  rw [print_deg hi] at hx2
  refine ⟨Finset.disjoint_left.mpr (fun j hj hk =>
    Finset.disjoint_left.mp hd (Finset.mem_image_of_mem φ hj) (Finset.mem_image_of_mem φ hk)),
    i,hi',?_,?_,hx2,?_⟩
  · exact fun hj => hnb (subset_verts (Finset.mem_sdiff.mp he).1
      (Finset.mem_of_mem_erase (hse.symm ▸ Finset.mem_image_of_mem φ hj)))
  · exact fun hj => hnb (subset_verts (Finset.mem_sdiff.mp hf).1
      (Finset.mem_of_mem_erase (htf.symm ▸ Finset.mem_image_of_mem φ hj)))
  apply Avatar.shape (φ:=freshLift φ z) _ hζ
  rw [←del_print hζ,←hmap]
  change Avatar (del _ {φ i})
  rw [hdel]
  exact h.right.toAvatar

end Liu757

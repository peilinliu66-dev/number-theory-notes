module

public import OPL.Liu757.Planted

@[expose] public section

/-!
# Transfer finite rim certificates, excluding the hub of F
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {β : Type*} [DecidableEq β] {R₀ : Family β} {j₀ : β} {φ : β → α}

lemma Joined.mapRows (f : β → α) (hj : Joined R₀) : Joined (R₀.image (Finset.image f)) := by
  intro F hs hn hne hd
  let A := R₀.filter (fun e => e.image f ∈ F)
  obtain ⟨g,hg⟩ := hn
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp (hs hg)
  obtain ⟨g',hg'⟩ := hne
  obtain ⟨hg',hng⟩ := Finset.mem_sdiff.mp hg'
  obtain ⟨e',he',rfl⟩ := Finset.mem_image.mp hg'
  have hA : A.Nonempty := ⟨e,Finset.mem_filter.mpr ⟨he,hg⟩⟩
  have hB : (R₀ \ A).Nonempty :=
    ⟨e',Finset.mem_sdiff.mpr ⟨he',fun ha => hng (Finset.mem_filter.mp ha).2⟩⟩
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp (hj A (Finset.filter_subset ..) hA hB)
  obtain ⟨a,ha,hax⟩ := mem_verts.mp hx
  obtain ⟨b,hb,hbx⟩ := mem_verts.mp hx'
  obtain ⟨hb,hb'⟩ := Finset.mem_sdiff.mp hb
  exact Finset.disjoint_left.mp hd (subset_verts (Finset.mem_filter.mp ha).2
    (Finset.mem_image_of_mem f hax)) (subset_verts (Finset.mem_sdiff.mpr
    ⟨Finset.mem_image_of_mem (Finset.image f) hb,
      fun h => hb' (Finset.mem_filter.mpr ⟨hb,h⟩)⟩) (Finset.mem_image_of_mem _ hbx))


lemma Planted.mapRows (hi : Function.Injective φ) (hs : embeds R₀ φ E) (ht : 2 ≤ deg R₀ j₀)
    (hj : Joined (del R₀ {j₀})) (hc : verts R₀ \ {j₀} ⊆ verts (del R₀ {j₀})) :
    Planted E (φ j₀) (R₀.image (Finset.image φ)) := by
  have hm : (del R₀ {j₀}).image (Finset.image φ) ⊆ del (R₀.image (Finset.image φ)) {φ j₀} := by
    intro e he
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hA,ha⟩ := mem_del.mp hA
    refine mem_del.mpr ⟨Finset.mem_image_of_mem _ hA,?_⟩
    simp [Finset.mem_image_of_mem,Finset.mem_image,hi.eq_iff] at ha ⊢
    exact ha
  have hr : del (R₀.image (Finset.image φ)) {φ j₀} = (del R₀ {j₀}).image (Finset.image φ) := by
    refine Finset.Subset.antisymm ?_ hm
    intro e he
    obtain ⟨he,ha⟩ := mem_del.mp he
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp he
    refine Finset.mem_image_of_mem _ (mem_del.mpr ⟨hA,?_⟩)
    simp [Finset.mem_image,hi.eq_iff] at ha ⊢
    exact ha
  refine ⟨hs,?_,hr ▸ hj.mapRows φ,?_⟩
  · have hh : (fan R₀ j₀).image (Finset.image φ) ⊆ fan (R₀.image (Finset.image φ)) (φ j₀) := by
      intro e he
      obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp he
      exact mem_fan.mpr ⟨Finset.mem_image_of_mem _ (mem_fan.mp hA).1,
        Finset.mem_image_of_mem _ (mem_fan.mp hA).2⟩
    have hh' := Finset.card_le_card hh
    rw [Finset.card_image_of_injective _ (Finset.image_injective hi),fan,fan,inc_singleton,
        inc_singleton] at hh'
    exact ht.trans hh'
  intro x hx
  obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨e,he,hxe⟩ := mem_verts.mp hx
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨i,hie,rfl⟩ := Finset.mem_image.mp hxe
  have hn : i ≠ j₀ := fun h' => hx' (Finset.mem_singleton.mpr (congrArg φ h'))
  obtain ⟨B,hB,hBi⟩ := mem_verts.mp (hc (Finset.mem_sdiff.mpr ⟨subset_verts hA hie,by simpa using hn⟩))
  exact subset_verts (hm (Finset.mem_image_of_mem _ hB)) (Finset.mem_image_of_mem _ hBi)

def AllCuts (D : Family β) : Prop := ∀ F ∈ D.powerset, F.Nonempty →
    (D \ F).Nonempty → ¬Disjoint (verts F) (verts (D \ F))

instance (D : Family β) : Decidable (AllCuts D) := by unfold AllCuts;infer_instance

lemma allCuts_joined (hh : AllCuts R₀) : Joined R₀ :=
  fun F hs hn hu => hh F (Finset.mem_powerset.mpr hs) hn hu

end Liu757

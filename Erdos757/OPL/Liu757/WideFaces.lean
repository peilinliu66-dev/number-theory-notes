module

public import OPL.Liu757.Rewired
public import OPL.Liu757.Peel
public import OPL.Liu757.CubicTable

@[expose] public section

/-!
# The eight and only eight exceptional lists when all three links touch the block
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}

open Block

namespace Wide

variable (h : Wide O E B F b v)
include h


lemma view (he : e ∈ F) (ht : (b.read e).Nonempty) : b.read e ∈ faces b.t := by
  have hs := h.size he
  have hc := Finset.card_pos.mpr ht
  by_cases hh : (b.read e).card = 1
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hh
    have hi' := (Finset.mem_filter.mp (show i ∈ b.read e by simp [hi])).1
    rw [hi]
    simpa using face_table b.t i hi' i hi' (.inl rfl)
  obtain ⟨i,j,hne,ht'⟩ := Finset.card_eq_two.mp (show (b.read e).card = 2 by omega)
  have hi : i ∈ b.read e := by simp [ht']
  have hj : j ∈ b.read e := by simp [ht']
  rw [ht']
  exact face_table b.t i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
    (.inr (fun _ hr hir => h.read_ok he hi hj hne hr hir))

lemma exceptional (ht : ∀ e ∈ F, (b.read e).Nonempty) : Obstruct b.t (F.image b.read) := by
  obtain ⟨e,f,g,hef,heg,hfg,hs⟩ := Finset.card_eq_three.mp h.cubic
  have he : e ∈ F := by simp [hs]
  have hf : f ∈ F := by simp [hs]
  have hg : g ∈ F := by simp [hs]
  rcases three_table b.t _ (h.view he (ht _ he)) _ (h.view hf (ht _ hf))
    _ (h.view hg (ht _ hg)) (h.read_disj he hf hef) (h.read_disj he hg heg)
      (h.read_disj hf hg hfg) with h₁|h₂|h₃|h₄|h₅
  · obtain ⟨hh,T,hT,hT',hT''⟩ := h₁
    exact False.elim (h.plain_fail hs he hh hT hT' hT'')
  · obtain ⟨hh,T,hT,hT',hT''⟩ := h₂
    exact False.elim (h.plain_fail (show F = {f,e,g} by rw [hs];ext;simp;tauto)
      hf hh hT hT' hT'')
  · obtain ⟨hh,T,hT,hT',hT''⟩ := h₃
    exact False.elim (h.plain_fail (show F = {g,e,f} by rw [hs];ext;simp;tauto)
      hg hh hT hT' hT'')
  · obtain ⟨i,hi,T,hT,h₁,h₂,h₃⟩ := h₄
    exact False.elim (h.side_fail hs hi hT h₁ h₂ h₃)
  · rw [hs,Finset.image_insert,Finset.image_insert,Finset.image_singleton]
    exact h₅

lemma mass : 3 ≤ ∑ e ∈ F, (b.read e).card := by
  have h₁ := h.sharp.strict (h.on.fits.mono
    (Finset.inter_subset_inter h.sub.1 (Finset.Subset.refl _)))
  have h₂ := h.intact
  have h₃ := pos_diff h.sub.1 b.int
  rw [←h.out,pos_left F] at h₃
  simp_rw [b.read_card]
  unfold credit at *
  omega

lemma outside_triple (he : e ∈ F) (he' : b.read e = ∅) :
    ∃ f g, F = {e,f,g} ∧ e ≠ f ∧ e ≠ g ∧ f ≠ g ∧
      b.read f ∈ faces b.t ∧ b.read g ∈ faces b.t ∧
      3 ≤ (b.read f).card + (b.read g).card := by
  obtain ⟨f,g,hfg,hfg'⟩ := Finset.card_eq_two.mp (show (F.erase e).card = 2 by
    have := Finset.card_erase_add_one he;rw [h.cubic] at this;omega)
  obtain ⟨hf',hf⟩ := Finset.mem_erase.mp (show f ∈ F.erase e by simp [hfg'])
  obtain ⟨hg',hg⟩ := Finset.mem_erase.mp (show g ∈ F.erase e by simp [hfg'])
  have hs : F = {e,f,g} := by rw [←hfg',Finset.insert_erase he]
  have hm := h.mass
  rw [hs,Finset.sum_insert (by simp [hf'.symm,hg'.symm]),Finset.sum_insert
    (by simp [hfg]),Finset.sum_singleton,he',Finset.card_empty] at hm
  have := h.size hf
  have := h.size hg
  exact ⟨f,g,hs,hf'.symm,hg'.symm,hfg,h.view hf (Finset.card_pos.mp (by omega)),
    h.view hg (Finset.card_pos.mp (by omega)),by omega⟩

lemma clash (he : e ∈ F) (he' : b.read e = ∅) :
    ¬ Can (del B b.int) {e.erase v,b.ext} := by
  obtain ⟨f,g,hs,_,_,hfg,hf,hg,hk⟩ := h.outside_triple he he'
  rintro ⟨T,hT,hcov⟩
  obtain ⟨x,hx⟩ := hcov _ (Finset.mem_insert_self ..)
  obtain ⟨y,hy⟩ := hcov _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨hy,hy'⟩ := Finset.mem_inter.mp hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨U,hu,h₁,h₂⟩ := two_table b.t _ hf _ hg
    (h.read_disj (by simp [hs]) (by simp [hs]) hfg) hk _ hi
  obtain ⟨hc,hm⟩ := Frame.plainOrSide (b:=b) hi hu
  exact h.no_extension hT (enlarge hm (Finset.insert_subset (Finset.mem_union_right _ hy')
    Finset.subset_union_left))
    (trans3 hs ⟨x,Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp
      (Finset.mem_inter.mp hx).1).2,Finset.mem_union_right _ (Finset.mem_inter.mp hx).2⟩⟩
      (Frame.hit h₁ Finset.subset_union_left) (Frame.hit h₂ Finset.subset_union_left)) hc.le

end Wide
end Liu757

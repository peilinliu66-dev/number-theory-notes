module

public import OPL.Liu757.Repack

@[expose] public section

/-!
# A special piece with a single simple demand
The first saving emits a cover of the old part of the special piece;
the second saving absorbs it. One need not assume a particular shape
for the other two blocks or for any other demands.
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


variable {a : Frame α} {u v : α}

/-- hJ is encoded by f, xJ by e, u by h in the source notation. -/
structure Solo (O E K : Family α) (a : Frame α) (e f : Finset α) (x u : α) : Prop where
  on : a.On O E
  defect : credit E a.int = 1
  extra : a.Extra E e x
  tip : u ∈ a.ext
  demand : f = insert u (e.erase x)
  mem : f ∈ K
  piece : Piece K
  remote : Disjoint a.int (verts K)
  old : K.erase f ⊆ del E a.int

def door (E K : Family α) (a : Frame α) (f : Finset α) : Finset α :=
  verts K ∩ verts (del E a.int \ K.erase f)

lemma Solo.first (hs : Solo O E K a e f x u) : u ∈ f := by rw [hs.demand];simp
lemma Solo.inK (hs : Solo O E K a e f x u) : u ∈ verts K := subset_verts hs.mem hs.first
lemma Solo.contain (hs : Solo O E K a e f x u) : e.erase x ⊆ f := by
  rw [hs.demand]; exact Finset.subset_insert ..

lemma Frame.another (hu : u ∈ a.ext) : ∃ v ∈ a.ext, u ≠ v := by
  by_contra! hh
  have hsub : a.ext ⊆ {u} := fun z hz => Finset.mem_singleton.mpr (hh z hz).symm
  have hk := Finset.card_le_card hsub
  rw [a.two,Finset.card_singleton] at hk
  omega

lemma Solo.prepare (hs : Solo O E K a e f x u) (h : Piece E)
    (hv : v ∈ a.ext) (huv : u ≠ v) :
    ∃ T, IsTransversal (del E a.int) T ∧ 2 ≤ (T ∩ a.int).card ∧
      (∀ R, IsTransversal (K.erase f) R →
        T ∩ verts K ∩ verts (del E a.int \ K.erase f) ⊆ R →
        (T ∩ a.int).card + (T ∩ verts K).card < 3 + R.card) ∧
      u ∈ T ∧ (e.erase x ∩ T).Nonempty := by
  obtain ⟨g,hg,hvg⟩ := mem_verts.mp (a.vext hv)
  obtain ⟨T,ht,hcard,_⟩ := h.crit.saving h.clean (hs.on.sub hg)
  have ht' := ht.1.mono (erase_at (hs.on.contacts hg))
  have ht'' : IsTransversal (E \ (Inc E a.int ∪ K.erase f)) T := by
    rw [peel_back]
    exact ht'.mono Finset.sdiff_subset
  obtain ⟨U,_,hc,hU⟩ := hs.on.trio (by rw [hs.defect];decide)
  have hprice (R : Finset α) (hR : IsTransversal (K.erase f) R)
      (hsub : T ∩ verts K ∩ verts (del E a.int \ K.erase f) ⊆ R) :
      (T ∩ a.int).card + (T ∩ verts K).card < 3 + R.card := by
    have hn := union_price ht'' hcard hU hR hs.remote hsub
    rwa [hc] at hn
  have hC := restrict_cover (ht'.mono hs.old) (verts_mono (Finset.erase_subset ..))
  have htwo := hprice _ hC Finset.inter_subset_left
  have hbase : IsTransversal a.rows (insert v T) := by
    intro d hd
    by_cases hde : d = g
    · subst d
      exact ⟨v,Finset.mem_inter.mpr ⟨hvg,Finset.mem_insert_self ..⟩⟩
    exact enlarge ht.1 (Finset.subset_insert _ T) _ (Finset.mem_erase.mpr ⟨hde,hs.on.sub hd⟩)
  have heq : insert v T ∩ a.int = T ∩ a.int := by
    have hv' := Finset.disjoint_left.mp a.disj hv
    ext z
    simp only [Finset.mem_inter,Finset.mem_insert]
    grind
  have htwo' : (insert v T ∩ a.int).card ≤ 2 := by rw [heq];omega
  have hut := (Finset.mem_insert.mp (a.forces hbase htwo' hs.tip)).resolve_left huv
  have hxx : x ∉ T := by
    intro hxt
    exact (hs.on.extra_forbidden h hs.defect hs.extra).2
      (Frame.few_uni (hbase.mono a.mid_sub) htwo'
        (Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hxt,hs.extra.inside⟩))
  have he : e ∈ E.erase g := Finset.mem_erase.mpr
    ⟨fun heq => hs.extra.out (heq ▸ hg),hs.extra.live⟩
  obtain ⟨z,hz⟩ := ht.1 _ he
  obtain ⟨hz,hzt⟩ := Finset.mem_inter.mp hz
  have hm := a.mid_lower (hbase.mono a.mid_sub)
  rw [heq] at hm
  exact ⟨T,ht',hm,hprice,hut,z,Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr
    ⟨fun eq => hxx (eq ▸ hzt),hz⟩,hzt⟩⟩

lemma Solo.export_cover (hs : Solo O E K a e f x u) (h : Piece E)
    (hd : (door E K a f).card ≤ 1) :
    ∃ T, IsTransversal (K.erase f) T ∧ T.card ≤ τ (K.erase f) + 1 ∧
      u ∈ T ∧ (e ∩ T).Nonempty ∧ door E K a f ⊆ T := by
  obtain ⟨v,hv,huv⟩ := Frame.another hs.tip
  obtain ⟨T,ht,hcost,hprice,hu,z,hz⟩ := hs.prepare h hv huv
  obtain ⟨hz,hzt⟩ := Finset.mem_inter.mp hz
  let W := T ∩ verts K
  have hW := restrict_cover (ht.mono hs.old) (verts_mono (Finset.erase_subset ..))
  have hu' : u ∈ W := Finset.mem_inter.mpr ⟨hu,hs.inK⟩
  have htau := failed_erase hs.piece hs.mem hW ⟨u,Finset.mem_inter.mpr ⟨hs.first,hu'⟩⟩
  obtain ⟨R,hR⟩ := (hs.piece.clean.mono (Finset.erase_subset f K)).opt
  have hcover := enlarge hR.1 (Finset.subset_union_left (s₂:=door E K a f))
  have hp := hprice _ hcover (fun y hy => Finset.mem_union_right _
    (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).2,
      (Finset.mem_inter.mp hy).2⟩))
  have hh := Finset.card_union_le R (door E K a f)
  rw [hR.2] at hh
  refine ⟨W,hW,by unfold W;omega,hu',⟨z,Finset.mem_inter.mpr
    ⟨(Finset.mem_erase.mp hz).2,Finset.mem_inter.mpr
      ⟨hzt,subset_verts hs.mem (hs.contain hz)⟩⟩⟩,?_⟩
  intro y hy
  have heq : T ∩ verts K ∩ verts (del E a.int \ K.erase f) ⊆ W := Finset.inter_subset_left
  by_contra hn
  have hempty : T ∩ verts K ∩ verts (del E a.int \ K.erase f) ⊆ R := by
    intro b hb
    have hb' : b ∈ door E K a f := Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hb).1).2,(Finset.mem_inter.mp hb).2⟩
    exact False.elim (hn ((Finset.card_le_one.mp hd b hb' y hy) ▸ (heq hb)))
  have hp' := hprice R hR.1 hempty
  rw [hR.2] at hp'
  omega


lemma Solo.door_pressure (hs : Solo O E K a e f x u) (h : Piece E)
    (hend : a.ext ∩ verts K ⊆ {u}) :
    2 ≤ (door E K a f).card := by
  by_contra! hh
  obtain ⟨R,hR,hcard,hu,hx,hdoor⟩ := hs.export_cover h (by omega)
  obtain ⟨T,ht,hend',_⟩ := hs.on.save_extra h hs.defect hs.extra
  have hW := restrict_cover (ht.1.mono hs.old) (verts_mono (Finset.erase_subset ..))
  have hu' := Finset.mem_inter.mpr ⟨hend' hs.tip,hs.inK⟩
  have htau := failed_erase hs.piece hs.mem hW ⟨u,Finset.mem_inter.mpr ⟨hs.first,hu'⟩⟩
  have hs' : T ∩ verts K ∩ verts (del E a.int \ K.erase f) ⊆ R := by
    intro z hz
    exact hdoor (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).2,
      (Finset.mem_inter.mp hz).2⟩)
  have ht' := repack_min ht hR hs' (by omega)
  apply hs.on.no_save h hs.defect hs.extra ht'
  · intro z hz
    by_cases hz' : z ∈ verts K
    · have hzu := Finset.mem_singleton.mp (hend (Finset.mem_inter.mpr ⟨hz,hz'⟩))
      exact Finset.mem_union_right _ (hzu ▸ hu)
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hend' hz,hz'⟩)
  exact hx.mono (Finset.inter_subset_inter (Finset.Subset.refl _) Finset.subset_union_right)

end Liu757

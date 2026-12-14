module

public import OPL.Liu757.Enclosed

@[expose] public section

/-!
# Using the reserved row to force a change of block
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}


lemma at_most (hv : ∀ g ∈ F, (g ∩ I).card ≤ k) : (pos F I).card ≤ F.card * k := by
  rw [pos_left]
  simpa only [Finset.sum_const,smul_eq_mul] using Finset.sum_le_sum hv

lemma at_least (hv : ∀ g ∈ F, k ≤ (g ∩ I).card) : F.card * k ≤ (pos F I).card := by
  rw [pos_left]
  simpa only [Finset.sum_const,smul_eq_mul] using Finset.sum_le_sum hv

lemma Refusal.gain (hf : Refusal E P B F) (hs : seats E B = 2) (he : e ∈ F)
    (hh : 2 ≤ (e ∩ verts B).card) : 4 ≤ (pos F (verts B)).card := by
  have hk := hf.full
  rw [hs] at hk
  have h₁ := Finset.card_erase_add_one he
  have h₂ : (F.erase e).card * 1 ≤ (pos (F.erase e) (verts B)).card := by
    apply at_least
    intro g hg
    exact Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp
      (hf.touch g (Finset.mem_erase.mp hg).2))
  have h₃ := pos_add_edges (verts B)
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase e F))
  rw [Finset.singleton_union,Finset.insert_erase he,pos_left {e},Finset.sum_singleton] at h₃
  omega

lemma Refusal.spillage (hf : Refusal E P B F) (hb : B ∈ P)
    (ht : ∀ g ∈ rejected E P, (g ∩ verts (total P)).card ≤ k + 1) :
    (pos (rejected E P \ F) (verts B)).card ≤ (rejected E P \ F).card * k := by
  apply at_most
  intro g hg
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp (hf.other g hg)
  obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hx'
  have hs : insert x (g ∩ verts B) ⊆ g ∩ verts (total P) :=
    Finset.insert_subset (Finset.mem_inter.mpr ⟨hx,hin⟩)
      (Finset.inter_subset_inter (Finset.Subset.refl _) (verts_mono (sub_total hb)))
  have hh := (Finset.card_le_card hs).trans (ht _ (Finset.mem_sdiff.mp hg).1)
  rw [Finset.card_insert_of_notMem (fun hv => hout (Finset.mem_inter.mp hv).2)] at hh
  omega

namespace Panel

variable (h : Panel O E P)
include h

lemma capacity_tight (hs : Saturated E P) (hb : B ∈ P) (hn : (rejected E P).card ≤ 5)
    (hc : ∀ g ∈ rejected E P, g.card ≤ 3)
    (he : 6 * pot O B = 2 * ((ports E B).card : ℤ) + 3 * seats E B) :
    pot O B ≤ 2 := by
  by_contra! hbig
  obtain ⟨hs2,hval,hh⟩ :=
    h.sharp.thirds_tight (h.inside _ hb) (h.pack.piece _ hb) (h.good B hb) he
  obtain ⟨he',hl,hd,hb'⟩ := hh.resolve_left (by intro h';have := h'.1;omega)
  have hs2' := seats_two hs2
  have hir : (ports E B).card = (pos (rejected E P) (verts B)).card :=
    congrArg Finset.card (h.pack.ports_eq hb E)
  have hm : ∃ g ∈ rejected E P, 2 ≤ (g ∩ verts B).card := by
    by_contra! h'
    have := at_most (F:=rejected E P) (I:=verts B) (k:=1) (fun g hg => by exact Nat.le_of_lt_succ (h' g hg))
    omega
  obtain ⟨e,he,hwe⟩ := hm
  obtain ⟨F,hef,hf⟩ := h.refusal hs hb he
    (Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.card_pos.mp (by omega)))
  have h₁ := hf.gain hs2' hef hwe
  have h₂ : pos F (verts B) ⊆ pos F (verts (layout O B)) := by
    intro p hp
    have hp' := pos_mono (hf.sub.trans (rejected_at hb)) (Finset.Subset.refl _) hp
    change p ∈ ports E B at hp'
    rw [←hd] at hp'
    exact mem_pos.mpr ⟨(mem_pos.mp hp).1,(mem_pos.mp hp').2.1,(mem_pos.mp hp).2.2⟩
  have h₃ := h₁.trans (Finset.card_le_card h₂)
  obtain ⟨I,hi,hI⟩ := hf.concentrated ((h.good _ hb).tight he' hl) hs2'
    (fun g hg => hc g (hf.sub hg)) h₃
  have h₄ := Finset.card_le_card (hI.trans
    (pos_mono (hf.sub.trans (rejected_at hb)) (Finset.Subset.refl _)))
  rw [(hb' _ hi).2] at h₄
  omega

lemma choke (hs : Saturated E P) (hb : B ∈ P) (hn : (rejected E P).card ≤ 5)
    (hc : ∀ g ∈ rejected E P, g.card ≤ 3)
    (ht : (rejected E P).card ≤ 4 ∨
      ∀ g ∈ rejected E P, (g ∩ verts (total P)).card ≤ 2)
    (hi : (ports E B).card ≤ 7) : pot O B ≤ 2 := by
  by_contra! hv
  obtain ⟨_,he,hnl,hl,h2⟩ := h.big_block hb hv hi
  have ht' : 0 < L O B := by unfold excess at he; omega
  have heP : ∃ e ∈ rejected E P, ¬Disjoint e (verts B) := by
    have hp := h.i hb
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (ports E B).card by omega)
    exact ⟨_,h.port_row hb hp,Finset.not_disjoint_iff.mpr
      ⟨p.2,(mem_ports.mp hp).2.2,(mem_ports.mp hp).2.1⟩⟩
  obtain ⟨e,heP,htP⟩ := heP
  obtain ⟨F,_,hf⟩ := h.refusal hs hb heP htP
  have h₁ : (pos (rejected E P \ F) (verts B)).card ≤ 2 := by
    have hh := Finset.card_sdiff_add_card_eq_card hf.sub
    have hf' := hf.full
    rcases ht with ht|ht
    · have := hf.spillage (k:=2) hb (fun g hg =>
        (Finset.card_le_card Finset.inter_subset_left).trans (hc g hg))
      omega
    have := hf.spillage (k:=1) hb ht
    omega
  have hx {U : Finset α} (hu : U ⊆ verts B) :
      (pos (E \ B) U).card ≤ (pos F U).card + 2 := by
    have heq : pos (E \ B) U ⊆ pos (rejected E P) U := by
      intro p hp
      have hp' : p ∈ ports E B := pos_mono (Finset.Subset.refl _) hu hp
      exact mem_pos.mpr ⟨h.port_row hb hp',(mem_pos.mp hp).2⟩
    have := Finset.card_le_card heq
    have := (Finset.card_le_card (pos_mono (Finset.Subset.refl _) hu)).trans h₁
    have := pos_diff hf.sub U
    omega
  have h₃ := hx (chosen O B).1.sub
  unfold compressed at hl
  obtain ⟨I,hI,hsub⟩ := hf.concentrated ((h.good _ hb).tight he ht') h2
    (fun g hg => hc g (hf.sub hg)) (by omega)
  obtain ⟨J,hJ,hne⟩ := Finset.exists_mem_ne (show 1 < (layout O B).card by omega) I
  have hk := h.sharp.third_head (h.inside _ hb).1 hJ
  have hc' := (((h.good _ hb).tight he ht').intact _ (chosen_scored hJ)).2
  have hh := hx (chosen_scored hJ).1.sub
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (pos F J).card by omega)
  have hp' := hsub (pos_mono (Finset.Subset.refl _) (subset_verts hJ) hp)
  exact Finset.disjoint_left.mp ((chosen O B).1.disj hJ hI hne) (mem_pos.mp hp).2.1
    (mem_pos.mp hp').2.1

end Panel

end Liu757

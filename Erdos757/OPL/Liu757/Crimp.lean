module

public import OPL.Liu757.Tripod

@[expose] public section

/-!
# Merging two incompatible terminal leaves in the nonsingleton side
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {C : Family α}


structure Crimp (O E C : Family α) (e : Finset α) (x y z : α) : Prop where
  top : Crest O E
  sub : C ⊂ E
  piece : Piece C
  large : 1 < C.card
  cost : pot O C = 1
  tip : Pendant C e x
  dy : deg C y = 1
  dz : deg C z = 1
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  clash : ¬Compatible C x y
  full : ∀ I, Fits O C I → 18 ≤ (pos C I).card

namespace Crimp

variable (h : Crimp O E C e x y z)
include h


lemma apart (u : α) (hu : deg C u = 1) (hne : x ≠ u) : u ∉ e := by
  obtain ⟨g,hg⟩ := pendant_iff.mpr hu
  intro he
  have hge := hg.only h.tip.edge he
  subst g
  have hs := h.piece.ports h.tip.edge h.large
  have hd : e ∩ verts (C.erase e) ⊆ (e.erase x).erase u := by
    intro i hi
    obtain ⟨hi,h'⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_erase.mpr ⟨fun heq => hg.isolated (heq ▸ h'),
      Finset.mem_erase.mpr ⟨fun heq => h.tip.isolated (heq ▸ h'),hi⟩⟩
  have := hs.trans (Finset.card_le_card hd)
  have := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne.symm,he⟩ : u ∈ e.erase x)
  have := Finset.card_erase_add_one h.tip.tip
  have := h.top.size (h.sub.1 h.tip.edge)
  omega

lemma size : (e.image (fuse x y)).card = 3 := by
  rw [fuse_add h.tip.tip,Finset.card_insert_of_notMem
    (fun he => h.apart _ h.dy h.xy (Finset.mem_erase.mp he).2),
    Finset.card_erase_add_one h.tip.tip,h.top.size (h.sub.1 h.tip.edge)]

lemma here : y ∈ verts C := by
  obtain ⟨f,hf⟩ := pendant_iff.mpr h.dy
  exact hf.here

lemma tau : τ (project (fuse x y) C) = τ C := fuse_tau h.piece.clean h.clash

lemma quotient : Piece (project (fuse x y) C) := project_piece _ h.piece h.tau.ge

lemma fresh : e.image (fuse x y) ∉ C.erase e := by
  intro hh
  let g := e.image (fuse x y)
  obtain ⟨hn,he⟩ := Finset.mem_erase.mp hh
  have hi := project_inj (fuse x y) h.piece h.tau.ge
  apply hn
  apply hi he h.tip.edge
  exact fuse_same (fun hx => h.tip.isolated (subset_verts hh hx))

lemma room : verts (project (fuse x y) C) = (verts C).erase x :=
  h.tip.vtx h.here h.xy.symm

lemma smaller : measure (project (fuse x y) C) < measure E := by
  have hm := Finset.card_image_le (s:=C) (f:=Finset.image (fuse x y))
  have hh := Finset.card_erase_add_one h.tip.here
  apply lt_trans _ (measure_lt h.sub)
  rw [measure,measure,h.room]
  unfold project
  omega

lemma rate : 2 ≤ pot (O ∩ C.erase e) (project (fuse x y) C) := by
  have hh : bill (O ∩ C.erase e) (C.erase e) = bill O (C.erase e) :=
    bill_agree (by intro f hf;simp [hf])
  have hf : fee (O ∩ C.erase e) (e.image (fuse x y)) = 3 :=
    fee_mark h.size (fun he => h.fresh (Finset.mem_inter.mp he).2)
  have hb : bill (O ∩ C.erase e) (project (fuse x y) C) = 3 + bill O (C.erase e) := by
    rw [h.tip.pivot,←Finset.singleton_union,bill_add _ (by simp [h.fresh]),hh]
    simp [bill,hf]
  have hs := h.cost
  have hn := Finset.card_erase_add_one h.tip.here
  have ht := Finset.sum_erase_add C (fee O) h.tip.edge
  have := (fee_range O e).1
  unfold pot potOn at *
  rw [h.room,hb,h.tau]
  unfold bill at *
  omega

lemma any_size (hg : g ∈ project (fuse x y) C) : g.card = 3 := by
  rw [h.tip.pivot] at hg
  rcases Finset.mem_insert.mp hg with rfl|hh
  · exact h.size
  exact h.top.size (h.sub.1 (Finset.mem_erase.mp hh).2)

lemma admiss : Admiss (O ∩ C.erase e) (project (fuse x y) C) :=
  ⟨h.quotient.clean,fun _ he => (h.any_size he).le,h.top.admiss.ordinary.mono
    (fun _ he => by
      obtain ⟨ho,hc⟩ := Finset.mem_inter.mp (Finset.mem_inter.mp he).2
      exact Finset.mem_inter.mpr ⟨h.sub.1 (Finset.mem_erase.mp hc).2,ho⟩)⟩

end Crimp
end Liu757

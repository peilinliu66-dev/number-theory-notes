module

public import OPL.Liu757.Medal

@[expose] public section

/-!
# Labels and off-pairs for a three-way merger
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


def anchor (x u : α) (f : Finset α) : Finset α := insert x (f.erase u)
def carryOn (E C : Family α) (f g : Finset α) : Family α := (E \ C) \ {f,g}
def carried (E C : Family α) (x u v : α) (f g : Finset α) : Family α :=
  insert (anchor x u f) (insert (anchor x v g) (carryOn E C f g))
def shiftArms (x u v : α) (f g i : Finset α) : Finset α :=
  if i = f then anchor x u f else if i = g then anchor x v g else i

structure Relay (O E Q : Family α) (Z : Finset α) (C : Family α)
    (x u v y z : α) (T e f g : Finset α) : Prop extends Medal O E Q Z C x u v y z T where
  atX : Pendant (E \ C) e x
  atU : Pendant (E \ C) f u
  atV : Pendant (E \ C) g v
  ordX : e ∈ E ∩ O
  ordU : f ∈ E ∩ O
  ordV : g ∈ E ∩ O

lemma Medal.relay (h : Medal O E Q Z C x u v y z T) :
    ∃ e f g, Relay O E Q Z C x u v y z T e f g := by
  obtain ⟨e,he,he₀⟩ := h.rim_both h.rimX
  obtain ⟨f,hf,hf₀⟩ := h.rim_both h.rimU
  obtain ⟨g,hg,hg₀⟩ := h.rim_both h.rimV
  exact ⟨e,f,g,h,he,hf,hg,he₀,hf₀,hg₀⟩

namespace Relay
variable (h : Relay O E Q Z C x u v y z T e f g)
local notation "A₁" => anchor x u f
local notation "A₂" => anchor x v g
local notation "K₀" => carryOn E C f g
local notation "W₀" => carried E C x u v f g
local notation "J₀" => (Inter.inter O K₀)
local notation "φ₀" => shiftArms x u v f g
include h

lemma xC : x ∈ verts C := (mem_endsC.mp h.rimX).1
lemma uC : u ∈ verts C := (mem_endsC.mp h.rimU).1
lemma vC : v ∈ verts C := (mem_endsC.mp h.rimV).1
lemma yC : y ∈ verts C := (Finset.mem_sdiff.mp h.cenY).1
lemma zC : z ∈ verts C := (Finset.mem_sdiff.mp h.cenZ).1

lemma limb (hf : Pendant (E \ C) I i) (hi : i ∈ verts C) :
    Disjoint (I.erase i) (verts C) := by
  refine Finset.disjoint_left.mpr ?_
  intro j hj hc
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  exact hne (h.sep _ hf.edge _ hj _ hf.tip hc hi)

lemma distinct (hf : Pendant (E \ C) I i) (hi : i ∈ verts C)
    (hg : Pendant (E \ C) U l) (hl : l ∈ verts C) (hne : i ≠ l) : I ≠ U := by
  intro hh
  subst U
  exact hne (h.sep _ hf.edge _ hf.tip _ hg.tip hi hl)

lemma off (hf : Pendant (E \ C) I i) (hi : i ∈ endsC C)
    (hg : Pendant (E \ C) U l) (hl : l ∈ endsC C) (hne : i ≠ l) :
    ¬ I.erase i ⊆ U := by
  intro hs
  have ho := (h.calm hi).ordinary (mem_fan.mpr ⟨(Finset.mem_sdiff.mp hf.edge).1,hf.tip⟩)
  have ho' := (h.calm hl).ordinary (mem_fan.mpr ⟨(Finset.mem_sdiff.mp hg.edge).1,hg.tip⟩)
  have h₁ := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hf.edge).1,ho⟩
  have h₂ := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hg.edge).1,ho'⟩
  have ht := h.lin.linear _ h₁ _ h₂ (h.distinct hf (mem_endsC.mp hi).1 hg (mem_endsC.mp hl).1 hne)
  have hh := (Finset.card_le_card (Finset.subset_inter (Finset.erase_subset ..) hs)).trans ht
  have := h.lin.card3 _ h₁
  have := Finset.card_erase_add_one hf.tip
  omega

lemma fg : f ≠ g := h.distinct h.atU h.uC h.atV h.vC h.uv
lemma ef : e ≠ f := h.distinct h.atX h.xC h.atU h.uC h.xu
lemma eg : e ≠ g := h.distinct h.atX h.xC h.atV h.vC h.xv
lemma fOff : Disjoint (f.erase u) (verts C) := h.limb h.atU h.uC
lemma gOff : Disjoint (g.erase v) (verts C) := h.limb h.atV h.vC

lemma newRow (hf : Pendant (E \ C) I i) (hi : i ∈ endsC C) (hne : i ≠ x) :
    (anchor x i I).card = 3 ∧ anchor x i I ∉ (E \ C) := by
  have hq := h.limb hf (mem_endsC.mp hi).1
  constructor
  · have hr : x ∉ I.erase i := fun hh => Finset.disjoint_left.mp hq hh h.xC
    rw [anchor,Finset.card_insert_of_notMem hr,Finset.card_erase_add_one hf.tip]
    exact h.lin.card3 _ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hf.edge).1,
      (h.calm hi).ordinary (mem_fan.mpr ⟨(Finset.mem_sdiff.mp hf.edge).1,hf.tip⟩)⟩)
  intro hs
  have he := h.atX.only hs (Finset.mem_insert_self ..)
  exact h.off hf hi h.atX h.rimX hne (he ▸ (Finset.subset_insert x (I.erase i)))

lemma unique : A₁ ≠ A₂ := by
  intro he
  apply h.off h.atU h.rimU h.atV h.rimV h.uv
  intro i hi
  have hh : i ∈ A₂ := by rw [←he];exact Finset.mem_insert_of_mem hi
  exact Finset.mem_of_mem_erase ((Finset.mem_insert.mp hh).resolve_left
    (fun eq => Finset.disjoint_left.mp h.fOff hi (eq.symm ▸ h.xC)))

lemma new1 : (A₁).card = 3 ∧ A₁ ∉ E \ C := h.newRow h.atU h.rimU h.xu.symm
lemma new2 : (A₂).card = 3 ∧ A₂ ∉ E \ C := h.newRow h.atV h.rimV h.xv.symm

end Relay
end Liu757

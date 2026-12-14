module

public import OPL.Liu757.Towboat

@[expose] public section

/-!
# The genuine hub alternative cannot occur on this four-arm contact pattern
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


namespace Fleet
variable (p : Fleet α)
open Dock
attribute [local irreducible] f7

lemma span : 5 ≤ p.contacts.card := by
  have hh := (p.legs.gauge (impasse p.hw)).gate
  rw [show p.U ∪ p.T ∪ p.I ∪ p.V = p.contacts by unfold contacts;ac_rfl] at hh
  have hq := p.ring.w0.three
  have hc : (p.U ∪ p.V).card = 4 := by
    rw [Finset.card_union_of_disjoint p.ring.d0,p.ring.t0,p.ring.t1]
  by_contra! hn
  have he : p.U ∪ p.V = p.contacts :=
    Finset.eq_of_subset_of_card_le (fun i hi => Finset.mem_union_left _ (Finset.mem_union_left _ hi)) (by omega)
  rw [he] at hq
  omega

lemma wide : 8 ≤ (verts p.block).card := by
  have hh : p.d.top ∪ p.contacts ⊆ verts p.block := by
    refine Finset.union_subset (subset_verts (Finset.mem_insert_self ..)) ?_
    have aux {i : α} {L : Finset α} (he : insert i L ∈ p.block) :
        L ⊆ verts p.block := (Finset.subset_insert ..).trans (subset_verts he)
    exact Finset.union_subset (Finset.union_subset (Finset.union_subset
      (aux (i:=p.d.point) (L:=p.U) (by simp [block,jaws,left]))
      (aux (i:=p.d.point) (L:=p.V) (by simp [block,jaws,right])))
      (aux (i:=p.d.ρ 2) (L:=p.T) (by simp [block,jaws,port])))
      (aux (i:=p.d.ρ 3) (L:=p.I) (by simp [block,jaws,star]))
  have hm := Finset.card_le_card hh
  rw [Finset.card_union_of_disjoint (p.dry'.symm.mono_left p.keel),p.d.head3] at hm
  have := p.span;omega

def Gate (D : Family α) := ∀ g ∈ D, ¬ Disjoint g p.d.top → g ∈ p.block

lemma normal (ho : Disjoint (verts B) (verts p.d.core)) : p.Gate (p.block ∪ B) := by
  intro g hg hn
  exact (Finset.mem_union.mp hg).resolve_right (fun hh =>
    hn (ho.mono (subset_verts hh) p.keel))

lemma gate_mono (hd : p.Gate D) (h : G ⊆ D) : p.Gate G := fun g hg => hd g (h hg)

lemma upper (hd : p.Gate D) : fan D p.d.point ⊆ {p.d.top,p.left,p.right} := by
  intro g hg
  obtain ⟨hg,hx⟩ := mem_fan.mp hg
  have hr := hd _ hg (Finset.not_disjoint_iff.mpr ⟨_,hx,Finset.mem_insert_self ..⟩)
  simp only [block,jaws,Finset.mem_insert,Finset.mem_singleton] at hr ⊢
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · simp [port,point,p.legs.a3.avoids] at hx
  simp [star,point,p.legs.a4.avoids] at hx

lemma lateral (hd : p.Gate D) (hg : g ∈ D) :
    (p.d.ρ 2 ∈ g → g = p.d.top ∨ g = p.port) ∧
    (p.d.ρ 3 ∈ g → g = p.d.top ∨ g = p.star) := by
  constructor
  · intro hx
    have hr := hd _ hg (Finset.not_disjoint_iff.mpr ⟨_,hx,by simp [top]⟩)
    simp only [block,jaws,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;>
      simp [left,right,point,star,p.legs.a0.avoids,p.legs.a1.avoids,p.legs.a4.avoids] at hx ⊢
  intro hx
  have hr := hd _ hg (Finset.not_disjoint_iff.mpr ⟨_,hx,by simp [top]⟩)
  simp only [block,jaws,Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl <;>
      simp [left,right,point,port,p.legs.a0.avoids,p.legs.a1.avoids,p.legs.a3.avoids] at hx ⊢

lemma forced (hd : p.Gate D) (hc : deg D p.d.point = 3) :
    fan D p.d.point = {p.d.top,p.left,p.right} := by
  apply Finset.eq_of_subset_of_card_le (p.upper hd)
  rw [fan,inc_singleton,hc]
  exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
    ((Finset.card_insert_le ..).trans (by simp)) _)

lemma noHub (hd : p.Gate D) (hh : Avatar D) (hc : deg D p.d.point = 3) (hn : D.card = 5) :
    False := by
  have hm := p.forced hd hc
  have ha : Hazard D D := ⟨Finset.Subset.refl _,Finset.card_pos.mp (by omega),.inr hh,
    fun _ hx => (hh.degree hx).1⟩
  have ht := (mem_fan.mp (show p.d.top ∈ fan D p.d.point by rw [hm];simp)).1
  have h2 := ha.press ht (show p.d.ρ 2 ∈ p.d.top by simp [top])
    (fun _ hg => (p.lateral hd hg).1)
  have h3 := ha.press ht (show p.d.ρ 3 ∈ p.d.top by simp [top])
    (fun _ hg => (p.lateral hd hg).2)
  have hs : p.block ⊆ D := by
    intro g hg
    simp only [block,jaws,Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl
    · exact ht
    · exact (mem_fan.mp (show p.left ∈ fan D p.d.point by rw [hm];simp)).1
    · exact (mem_fan.mp (show p.right ∈ fan D p.d.point by rw [hm];simp)).1
    · exact h2
    exact h3
  have := Finset.card_le_card (verts_mono hs)
  have := hh.size
  have := p.wide
  omega

end Fleet
end Liu757

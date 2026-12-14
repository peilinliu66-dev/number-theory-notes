module

public import OPL.Liu757.Afloat

@[expose] public section

/-!
# Uniform size and potentials; both markings refer to the very same reduction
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


variable {C : Family α} {n : Fin 7}


lemma selectArm (P : Collection α) : ∃ e : Finset α, (e = p.left ∨ e = p.right) ∧
    (e ∈ total P → p.left ∈ total P ∧ p.right ∈ total P) := by
  by_cases hh : p.left ∈ total P
  · exact ⟨p.right,.inr rfl,fun h => ⟨hh,h⟩⟩
  exact ⟨p.left,.inl rfl,fun h => (hh h).elim⟩

lemma emptyOut : ∅ ∉ p.mid := by
  intro hh
  rw [p.unroll] at hh
  rcases Finset.mem_union.mp hh with hh|hh
  · have := p.to3 hh; simp at this
  have := p.d.src.big (mem_del.mp hh).1; simp at this

lemma initial : p.Depot p.d.sand p.d.board ∅ := by
  refine ⟨p.d.sea_far (Finset.Subset.refl _),p.d.sea_far Finset.inter_subset_left,Finset.subset_insert ..,
    fun hh => p.emptyOut (Finset.mem_insert_of_mem (Finset.mem_union_right _ hh)),
    verts_mono p.d.cut.1,?_,?_,fun _ h => p.base h,p.l3⟩
  · intro g hg
    exact ⟨p.d.src.big (mem_del.mp hg).1,p.d.src.admiss.size _ (mem_del.mp hg).1⟩
  · intro g hg
    simp [board,hg]


lemma groundPay (he : e = p.left ∨ e = p.right) :
    bill (p.dye e p.d.board) p.mid + 11 = bill p.d.O p.d.E := by
  have ho : bill p.d.board p.d.sand = bill p.d.O p.d.sand :=
    bill_agree p.initial.old
  rw [p.unroll,p.initial.pay he,ho]
  have := p.oldPay
  omega

lemma groundFloor (he : e = p.left ∨ e = p.right) :
    9 * (τ p.mid : ℤ) - 9 * τ p.d.E + 22 ≤ pot (p.dye e p.d.board) p.mid := by
  have hv := p.initial.smaller
  have hu : p.across p.d.sand = p.mid := p.unroll.symm
  rw [hu] at hv
  have := p.d.src.high
  have := p.groundPay he
  unfold pot potOn at *
  omega

lemma upperBound (j : Finset α) (I : Finset α) :
    (pos ({j} : Family α) I).card ≤ j.card := by
  rw [pos_left,Finset.sum_singleton]
  exact Finset.card_le_card Finset.inter_subset_left

lemma midClean : Clean p.mid := by
  rw [p.unroll]
  exact (p.initial.adm (.inl rfl)).clean

lemma midMarch (hr : Reduces p.mid P) (he : e = p.left ∨ e = p.right)
    (hp : e ∈ total P → p.left ∈ total P ∧ p.right ∈ total P) :
    p.March (p.dye e p.d.board) p.mid {p.stern 5} e ∅ P 0 ∧
      p.sailing (p.dye e p.d.board) p.mid {p.stern 5} {p.back 5} 5 := by
  have hv : p.sailing (p.dye e p.d.board) (p.across p.d.sand) {p.stern 5} {p.back 5} 5 :=
    p.initial.launch (.inl rfl) he (Finset.mem_singleton_self _) (fun _ h _ => h)
      (fun _ hi => by simpa only [across,←p.unroll] using p.nearby (.inl rfl) hi)
  have h0 : ∅ ∉ p.across p.d.sand := by rw [across,←p.unroll];exact p.emptyOut
  have hd := p.initial.parade (.inl rfl) he hv (fun ha => (h0 ha).elim)
  have hx : p.across p.d.sand = p.mid := p.unroll.symm
  rw [hx] at hd hv
  exact ⟨⟨hd,hr,Finset.subset_insert ..,hp,p.initial.new,.inl ⟨p.emptyOut,rfl⟩⟩,hv⟩

end Fleet
end Liu757


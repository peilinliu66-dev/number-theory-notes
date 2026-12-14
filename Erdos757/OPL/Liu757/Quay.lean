module

public import OPL.Liu757.Admiral

@[expose] public section

/-!
# Labelling the marked rail of the first copy
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


structure Quay (α : Type*) [DecidableEq α] where
  O : Family α
  E : Family α
  Q : Family α
  Z : Finset α
  B : Family α
  ρ : Fin 7 → α
  inj : Function.Injective ρ
  ctx : Marina O E Q Z (printRows ρ f7) B
  mark : Z = {ρ 1, ρ 3, ρ 5}

lemma Marina.quay (h : Marina O E Q Z A B) : Nonempty (Quay α) := by
  rcases h.first.toAvatar with ⟨φ,hi,rfl⟩|⟨φ,hi,rfl⟩
  · obtain ⟨t,ht,hz⟩ := Finset.mem_image.mp h.onLeft
    have hn : (0 : Fin 7) ∉ t := by
      intro ht'
      have hc := h.leftDeg (show φ 0 ∈ Z by rw [←hz]; exact Finset.mem_image_of_mem _ ht')
      rw [print_deg hi] at hc
      exact (by decide +kernel : deg f7 0 ≠ 2) hc
    have hv : t = {1,3,5} ∨ t = {2,4,6} := by
      simp only [f7,Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl|ht <;> first | exact ht | exact False.elim (hn (by simp))
    rcases hv with rfl|rfl
    · exact ⟨⟨O,E,Q,Z,B,φ,hi,h,by simpa using hz.symm⟩⟩
    let p := Dock.turnLeft
    refine ⟨⟨O,E,Q,Z,B,φ ∘ p.π,hi.comp p.inj,?_,?_⟩⟩
    · rw [← print_comp,p.keep]; exact h
    change Z = {φ 2,φ 6,φ 4}
    rw [←hz]
    ext a
    simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton]
    tauto
  exact (q8_iff.mp h.no_q8 _ hi h.first.sub).elim

namespace Quay
variable (d : Quay α)

def core := printRows d.ρ f7
def bar : Finset α := {d.ρ 2,d.ρ 4,d.ρ 6}
def sOne : Finset α := {d.ρ 0,d.ρ 1,d.ρ 2}
def sTwo : Finset α := {d.ρ 0,d.ρ 3,d.ρ 4}
def sThree : Finset α := {d.ρ 0,d.ρ 5,d.ρ 6}

lemma name (i j : Fin 7) : d.ρ i = d.ρ j ↔ i = j := d.inj.eq_iff
lemma norm : d.core = {d.sOne,d.sTwo,d.sThree,d.Z,d.bar} := by
  simp [core,printRows,f7, d.mark,bar,sOne,sTwo,sThree]

lemma visits (e : Finset α) (he : e ∈ d.core) : e ∈ d.E := d.ctx.first.inside he
lemma barIn : d.bar ∈ d.E := d.visits _ (by rw [norm];simp)
lemma oneIn : d.sOne ∈ d.E := d.visits _ (by rw [norm];simp)
lemma twoIn : d.sTwo ∈ d.E := d.visits _ (by rw [norm];simp)
lemma threeIn : d.sThree ∈ d.E := d.visits _ (by rw [norm];simp)
lemma actor (i : Fin 7) : d.ρ i ∈ verts d.core := by
  rw [core,verts_print]
  exact Finset.mem_image_of_mem _ (by rw [show verts f7 = Finset.univ by decide +kernel];simp)
attribute [local irreducible] f7
lemma here (i : Fin 7) : d.ρ i ∈ verts d.E := by
  have hh := d.actor i
  rw [core] at hh
  exact verts_mono (E:=printRows d.ρ f7) (F:=d.E) d.ctx.first.inside hh

set_option maxHeartbeats 1800000 in
def rotate : Quay α where
  O := d.O
  E := d.E
  Q := d.Q
  Z := d.Z
  B := d.B
  ρ := d.ρ ∘ Dock.Trio.turn.π
  inj := d.inj.comp Dock.Trio.turn.inj
  ctx := by rw [← print_comp,Dock.Trio.turn.keep]; exact d.ctx
  mark := by
    change d.Z = {d.ρ 3,d.ρ 5,d.ρ 1}
    rw [d.mark]
    ext i
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto

end Quay
end Liu757

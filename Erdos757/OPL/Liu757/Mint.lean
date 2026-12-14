module

public import OPL.Liu757.AtomCore

@[expose] public section

/-!
# Unfolding a marked edge by two arms and a leaf
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {c : α}

def mint (B : Family α) (c u v x y z : α) : Family α :=
  insert {z,x,y} (insert {y,c,v} (insert {x,c,u} B))

structure Mint (O E : Family α) (c u v x y z : α) : Prop where
  adm : Admiss O E
  base : Piece E
  old : {c,u,v} ∈ E
  red : {c,u,v} ∉ O
  cu : c ≠ u
  cv : c ≠ v
  uv : u ≠ v
  dx : x ∉ verts E
  dy : y ∉ verts E
  dz : z ∉ verts E
  xy : x ≠ y
  zx : z ≠ x
  zy : z ≠ y
  left : ∀ e ∈ E ∩ O, c ∈ e → u ∉ e
  right : ∀ e ∈ E ∩ O, c ∈ e → v ∉ e

lemma trio (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) :
    ({x,y,z} : Finset α).card = 3 := by simp [h₁,h₂,h₃]

lemma arm_at_most (hn : x ∉ e) (hp : y ∈ e → z ∉ e) :
    (({x,y,z} : Finset α) ∩ e).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro p hp' q hq'
  simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton] at hp' hq'
  rcases hp' with ⟨rfl|rfl|rfl,hp'⟩ <;> rcases hq' with ⟨rfl|rfl|rfl,hq'⟩ <;> first
    | exact rfl
    | exact False.elim (hn hp')
    | exact False.elim (hn hq')
    | exact False.elim (hp hp' hq')
    | exact False.elim (hp hq' hp')

namespace Mint
variable (h : Mint O E c u v x y z)
include h

lemma here : ({c,u,v} : Finset α) ⊆ verts E := subset_verts h.old
lemma hc : c ∈ verts E := h.here (by simp)
lemma hu : u ∈ verts E := h.here (by simp)
lemma hv : v ∈ verts E := h.here (by simp)
lemma xc : x ≠ c := fun he => h.dx (he.symm ▸ h.hc)
lemma xu : x ≠ u := fun he => h.dx (he.symm ▸ h.hu)
lemma xv : x ≠ v := fun he => h.dx (he.symm ▸ h.hv)
lemma yc : y ≠ c := fun he => h.dy (he.symm ▸ h.hc)
lemma yu : y ≠ u := fun he => h.dy (he.symm ▸ h.hu)
lemma yv : y ≠ v := fun he => h.dy (he.symm ▸ h.hv)
lemma zc : z ≠ c := fun he => h.dz (he.symm ▸ h.hc)
lemma zu : z ≠ u := fun he => h.dz (he.symm ▸ h.hu)
lemma zv : z ≠ v := fun he => h.dz (he.symm ▸ h.hv)

lemma noX (he : e ∈ E) : x ∉ e := fun hh => h.dx (subset_verts he hh)
lemma noY (he : e ∈ E) : y ∉ e := fun hh => h.dy (subset_verts he hh)
lemma noZ (he : e ∈ E) : z ∉ e := fun hh => h.dz (subset_verts he hh)

lemma first : ({x,c,u} : Finset α) ∉ E := fun he => h.noX he (by simp)
lemma second : ({y,c,v} : Finset α) ∉ E := fun he => h.noY he (by simp)
lemma last : ({z,x,y} : Finset α) ∉ E := fun he => h.noZ he (by simp)

lemma apart : ({y,c,v} : Finset α) ≠ {x,c,u} := by
  intro he
  have : y ∈ ({x,c,u} : Finset α) := by rw [← he];simp
  simp [h.xy.symm,h.yc,h.yu] at this
lemma apart1 : ({z,x,y} : Finset α) ≠ {x,c,u} := by
  intro he
  have : z ∈ ({x,c,u} : Finset α) := by rw [← he];simp
  simp [h.zx,h.zc,h.zu] at this
lemma apart2 : ({z,x,y} : Finset α) ≠ {y,c,v} := by
  intro he
  have : z ∈ ({y,c,v} : Finset α) := by rw [← he];simp
  simp [h.zy,h.zc,h.zv] at this

lemma admiss : Admiss (mint O c u v x y z) (mint (E.erase {c,u,v}) c u v x y z) := by
  let B := E.erase {c,u,v}
  have hi : B ⊆ E := Finset.erase_subset ..
  have ha := (h.adm.mono hi).add_tip (trio h.xc h.xu h.cu)
    (fun e he => arm_at_most (h.noX (hi (Finset.mem_inter.mp he).1)) (h.left e
      (Finset.inter_subset_inter hi (Finset.Subset.refl O) he))) (Finset.mem_insert_self ..)
    (fun hh => h.dx (verts_mono hi hh))
  have hb : y ∉ verts (insert ({x,c,u} : Finset α) B) := by
    intro hn
    obtain ⟨e,he,hv⟩ := mem_verts.mp hn
    rcases Finset.mem_insert.mp he with rfl|he
    · simp [h.xy.symm,h.yc,h.yu] at hv
    exact h.noY (hi he) hv
  have hB := ha.add_tip (trio h.yc h.yv h.cv) (by
    intro e he
    obtain ⟨he,ho⟩ := Finset.mem_inter.mp he
    apply arm_at_most (fun hn => hb (subset_verts he hn))
    rcases Finset.mem_insert.mp he with rfl|he
    · simp [h.xv.symm,h.cv.symm,h.uv.symm]
    have hn : e ∈ O := (Finset.mem_insert.mp ho).resolve_left (fun hh => h.first (hh ▸ hi he))
    exact h.right e (Finset.mem_inter.mpr ⟨hi he,hn⟩)) (Finset.mem_insert_self ..) hb
  have hz : z ∉ verts (insert ({y,c,v} : Finset α) (insert {x,c,u} B)) := by
    intro hn
    obtain ⟨e,he,hv⟩ := mem_verts.mp hn
    simp only [Finset.mem_insert] at he
    rcases he with rfl|rfl|he
    · simp [h.zy,h.zc,h.zv] at hv
    · simp [h.zx,h.zc,h.zu] at hv
    exact h.noZ (hi he) hv
  apply hB.add_tip (trio h.zx h.zy h.xy) _ (Finset.mem_insert_self ..) hz
  intro e he
  have he := (Finset.mem_inter.mp he).1
  apply arm_at_most (fun hn => hz (subset_verts he hn))
  simp only [Finset.mem_insert] at he
  rcases he with rfl|rfl|he
  · simp [h.xy,h.xc,h.xv]
  · simp [h.xy.symm,h.yc,h.yu]
  exact fun _ => h.noY (hi he)

end Mint
end Liu757

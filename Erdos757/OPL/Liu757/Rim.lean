module

public import OPL.Liu757.Crest

@[expose] public section

/-!
# Propagation and an ordinary cubic point with a low neighbor
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}

lemma Joined.spread (h : Joined E) (p : α → Prop) (hx : x ∈ verts E) (hy : y ∈ verts E)
    (he : ∀ e ∈ E, ∀ x ∈ e, p x → ∀ y ∈ e, p y) (hpx : p x) : p y := by
  classical
  by_contra hn
  let D := E.filter (fun e => ∃ x ∈ e, p x)
  obtain ⟨e,he₁,hx⟩ := mem_verts.mp hx
  obtain ⟨f,hf,hy⟩ := mem_verts.mp hy
  have hd : D.Nonempty := ⟨e,Finset.mem_filter.mpr ⟨he₁,x,hx,hpx⟩⟩
  have hh : (E \ D).Nonempty := by
    refine ⟨f,Finset.mem_sdiff.mpr ⟨hf,?_⟩⟩
    intro hfd
    obtain ⟨_,z,hz,hp⟩ := Finset.mem_filter.mp hfd
    exact hn (he f hf z hz hp _ hy)
  obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp (h D (Finset.filter_subset ..) hd hh)
  obtain ⟨g,hg,hzg⟩ := mem_verts.mp hz
  obtain ⟨g',hg',hzg'⟩ := mem_verts.mp hz'
  obtain ⟨hg,i,hi,hp⟩ := Finset.mem_filter.mp hg
  obtain ⟨hg',hh'⟩ := Finset.mem_sdiff.mp hg'
  exact hh' (Finset.mem_filter.mpr ⟨hg',z,hzg',he _ hg _ hi hp _ hzg⟩)

lemma regular_size (h : ∀ e ∈ E, e.card = j) : (pos E (verts E)).card = E.card * j := by
  rw [pos_left]
  exact Finset.sum_const_nat (fun e he => by rw [Finset.inter_eq_left.mpr (subset_verts he),h _ he])

lemma regular_count (E : Family α) (U : Finset α) (h : ∀ x ∈ U, deg E x = k) :
    (pos E U).card = U.card * k := by
  rw [pos_right]
  exact Finset.sum_const_nat h

def Border (E : Family α) (v : α) : Prop :=
  deg E v = 3 ∧ ∃ e ∈ E, v ∈ e ∧ ∃ u ∈ e, deg E u = 2

lemma Border.here (h : Border E v) : v ∈ verts E := by
  obtain ⟨e,he,hv,_⟩ := h.2
  exact subset_verts he hv

namespace Crest

variable (h : Crest O E)
include h

lemma low : ∃ x ∈ verts E, deg E x = 2 := by
  by_contra! hn
  have hall : ∀ x ∈ verts E, deg E x = 3 :=
    fun x hx => (h.degrees hx).resolve_left (hn _ hx)
  have hs : E ⊆ E ∩ O := by
    intro e he
    obtain ⟨x,hx⟩ := h.piece.clean _ he
    have hv := subset_verts he hx
    exact Finset.mem_inter.mpr ⟨he,h.incident hv (hall _ hv)
      (mem_inc.mpr ⟨he,by simpa using hx⟩)⟩
  have hh := h.admiss.ordinary.gap E hs h.piece.ne
  have h₁ := regular_size (E:=E) (fun _ he => h.size he)
  have h₂ := regular_count E _ hall
  omega

lemma cubic : ∃ x ∈ verts E, deg E x = 3 := by
  by_contra! hn
  have hall : ∀ x ∈ verts E, deg E x = 2 :=
    fun x hx => (h.degrees hx).resolve_right (hn _ hx)
  have h₁ := regular_size (E:=E) (fun _ he => h.size he)
  have h₂ := regular_count E _ hall
  have hh := h.steep
  have hp := h.piece.twice
  have hm := h.many
  have hb := bill_lower O E
  unfold pot potOn at hh
  omega

lemma border : ∃ v, Border E v := by
  obtain ⟨v,hv,hv'⟩ := h.cubic
  obtain ⟨x,hx,hx'⟩ := h.low
  by_contra hn
  have ht : ∀ e ∈ E, ∀ i ∈ e, deg E i = 3 → ∀ j ∈ e, deg E j = 3 := by
    intro e he i hi hd j hj
    exact (h.degrees (subset_verts he hj)).resolve_left
      (fun hj' => hn ⟨i,hd,e,he,hi,j,hj,hj'⟩)
  have := h.piece.joined.spread (fun i => deg E i = 3) hv hx ht hv'
  omega

end Crest
end Liu757

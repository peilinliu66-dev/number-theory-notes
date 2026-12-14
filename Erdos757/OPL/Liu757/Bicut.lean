module

public import OPL.Liu757.Border

@[expose] public section

/-!
# The two sides have potential one and at most four external positions each
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {C : Family α}


structure Bicut (O E : Family α) (v : α) (B C : Family α) : Prop where
  site : Site O E v
  diff : B ≠ C
  eq : total {B,C} = del E {v}
  pack : Packing {B,C}

lemma Site.bicut (h : Site O E v) : ∃ B C, Bicut O E v B C := by
  obtain ⟨B,C,hb,hc,hp⟩ := h.split
  exact ⟨B,C,h,hb,hc,hp⟩

namespace Bicut

variable (h : Bicut O E v B C)
include h


lemma flip : Bicut O E v C B :=
  ⟨h.site,h.diff.symm,by rw [Finset.pair_comm];exact h.eq,
    by rw [Finset.pair_comm];exact h.pack⟩

lemma high : Crest O E := h.site.high

lemma piece : Piece B := h.pack.piece B (by simp)
lemma sides : B ∪ C = del E {v} := by simpa using h.eq
lemma under : B ⊆ del E {v} := h.sides ▸ Finset.subset_union_left
lemma proper : B ⊂ E := Finset.ssubset_of_subset_of_ssubset h.under h.site.lower
lemma good : Good O B := h.high.toChallenge.sub h.proper h.piece
lemma disj : Disjoint (verts B) (verts C) :=
  h.pack.disj (Finset.mem_insert_self ..)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h.diff
lemma edges : Disjoint B C :=
  h.pack.edges (by simp) (by simp) h.diff
lemma away : v ∉ verts B := fun hx => not_del E v (verts_mono h.under hx)
lemma onto : verts B ∪ verts C = verts E \ {v} := by rw [←verts_union,h.sides,h.site.room.1]

lemma t : τ B + τ C + 1 = τ E := by
  have ht := (h.high.piece.crit.available h.high.piece.clean h.site.here).drop h.high.piece.clean
  rwa [←h.sides,tau_add h.piece.clean h.flip.piece.clean h.disj] at ht

lemma entire : B ∪ C ∪ fan E v = E := by rw [h.sides];exact combine ..

lemma left_ports : ports E B = pos (fan E v) (verts B) := by
  rw [h.pack.ports_eq (show B ∈ ({B,C} : Collection α) by simp),h.eq,inc_del]

lemma price : seats E B = 1 ∧ (ports E B).card ≤ 4 ∧ pot O B ≤ 1 := by
  have hi : Inside E {B,C} := by
    intro D hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact h.proper
    exact h.flip.proper
  have hn : (E \ total {B,C}).Nonempty := Finset.card_pos.mp (by
    rw [h.eq,inc_del];exact Nat.zero_lt_of_lt (show 1 < (fan E v).card by rw [h.site.fan_size];decide))
  have hm := h.high.sharp.strict_rows h.pack hi hn
  have hl := h.pack.total_ports E
  have htot : (pos (fan E v) (verts (del E {v}))).card = 6 := by
    rw [pos_left,Finset.sum_const_nat (fun e he => h.site.two_hits e he),h.site.fan_size]
  rw [assignments,Finset.sum_insert (by simpa using h.diff),Finset.sum_singleton,
    h.eq,inc_del,h.site.fan_size] at hm
  rw [Finset.sum_insert (by simpa using h.diff),Finset.sum_singleton,
    h.eq,inc_del,htot] at hl
  have hb := (seats_spec h.piece E).1
  have hc := (seats_spec h.flip.piece E).1
  have h₂ := cap_lt_ports h.flip.proper h.high.piece h.flip.piece (h.flip.piece.one E)
  have hh := h.high.sharp.thirds h.proper h.piece h.good
  omega

lemma one : pot O B = 1 := by
  have hh := h.site.room.2
  rw [←h.eq,h.pack.pot,Finset.sum_insert (by simpa using h.diff),Finset.sum_singleton] at hh
  have := h.flip.price.2.2
  have := h.price.2.2
  omega

lemma outside (he : e ∈ fan E v) (hx : x ∈ e) (hn : x ≠ v) :
    x ∈ verts B ∨ x ∈ verts C := by
  apply Finset.mem_union.mp
  rw [h.onto]
  exact Finset.mem_sdiff.mpr ⟨subset_verts (mem_fan.mp he).1 hx,by simpa using hn⟩

lemma distinct (he : e ∈ fan E v) (hf : f ∈ fan E v) (hne : e ≠ f)
    (hx : x ∈ e) (hy : x ∈ f) : x = v := by
  obtain ⟨he',hev⟩ := mem_fan.mp he
  obtain ⟨hf',hfv⟩ := mem_fan.mp hf
  have heo := h.site.ordinary he
  have hfo := h.site.ordinary hf
  have hh := h.high.admiss.ordinary.l3.linear e (Finset.mem_inter.mpr ⟨he',heo⟩)
    f (Finset.mem_inter.mpr ⟨hf',hfo⟩) hne
  by_contra hn
  have hk : ({x,v} : Finset α) ⊆ e ∩ f :=
    Finset.insert_subset (Finset.mem_inter.mpr ⟨hx,hy⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hev,hfv⟩))
  have := Finset.card_le_card hk
  rw [Finset.card_pair hn] at this;omega

end Bicut
end Liu757

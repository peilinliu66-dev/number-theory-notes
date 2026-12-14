module

public import OPL.Liu757.MintCost

@[expose] public section

/-!
# Exact price and criticality of the two-arm replacement
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {c : α}
namespace Mint
variable (h : Mint O E c u v x y z)
local notation "Δ" => (insert c (insert u (singleton v)) : Finset α)
local notation "Λ" => (insert x (insert c (singleton u)) : Finset α)
local notation "Ξ" => (insert y (insert c (singleton v)) : Finset α)
local notation "Θ" => (insert z (insert x (singleton y)) : Finset α)
local notation "Ω" => mint (E.erase Δ) c u v x y z
local notation "Γ" => mint O c u v x y z
include h

lemma piece : Piece Ω := by
  refine ⟨⟨Θ,by simp [mint]⟩,h.admiss.clean,?_,h.joined⟩
  intro e he
  rw [h.cost,Nat.lt_succ_iff]
  simp only [mint,Finset.mem_insert] at he
  obtain ⟨T,hT⟩ := (h.base.clean.mono (Finset.erase_subset Δ E)).opt
  have ht := h.base.crit.save h.base.clean h.old
  have hs (a) : (insert a T).card ≤ τ E :=
    (Finset.card_insert_le ..).trans_eq (by rw [hT.2,ht])
  rcases he with rfl|rfl|rfl|he
  · obtain ⟨R,hR,hr⟩ := h.base.crit.available h.base.clean h.hc
    refine (tau_le (T:=R) ?_).trans_eq hR.2
    intro f hf
    obtain ⟨hne,hf⟩ := Finset.mem_erase.mp hf
    simp only [mint,Finset.mem_insert] at hf
    rcases hf with rfl|rfl|rfl|hf
    · contradiction
    · exact ⟨c,by simp [hr]⟩
    · exact ⟨c,by simp [hr]⟩
    exact hR.1 _ (Finset.mem_erase.mp hf).2
  · refine (tau_le (T:=insert x T) ?_).trans (hs x)
    intro f hf
    obtain ⟨hne,hf⟩ := Finset.mem_erase.mp hf
    simp only [mint,Finset.mem_insert] at hf
    rcases hf with rfl|rfl|rfl|hf
    · exact ⟨x,by simp⟩
    · contradiction
    · exact ⟨x,by simp⟩
    exact enlarge hT.1 (Finset.subset_insert x T) _ hf
  · refine (tau_le (T:=insert y T) ?_).trans (hs y)
    intro f hf
    obtain ⟨hne,hf⟩ := Finset.mem_erase.mp hf
    simp only [mint,Finset.mem_insert] at hf
    rcases hf with rfl|rfl|rfl|hf
    · exact ⟨y,by simp⟩
    · exact ⟨y,by simp⟩
    · contradiction
    exact enlarge hT.1 (Finset.subset_insert y T) _ hf
  obtain ⟨hne,he⟩ := Finset.mem_erase.mp he
  obtain ⟨R,hR,hl,_⟩ := h.base.crit.saving h.base.clean he
  obtain ⟨a,ha⟩ := lift (x:=x) (y:=y) (z:=z) (hit (Finset.mem_erase.mpr ⟨hne.symm,h.old⟩) hR.1 rfl)
  refine (tau_le (T:=insert a R) ?_).trans ((Finset.card_insert_le ..).trans_eq hl)
  intro f hf
  obtain ⟨hne,hf⟩ := Finset.mem_erase.mp hf
  simp only [mint,Finset.mem_insert] at hf
  rcases hf with rfl|rfl|rfl|hf
  · exact ha _ (by simp)
  · exact ha _ (by simp)
  · exact ha _ (by simp)
  exact enlarge hR.1 (Finset.subset_insert a R) _ (Finset.mem_erase.mpr ⟨hne,(Finset.mem_erase.mp hf).2⟩)

lemma in1 : Λ ∉ E.erase Δ := fun he => h.first (Finset.mem_erase.mp he).2
lemma in2 : Ξ ∉ insert Λ (E.erase Δ) :=
  fun he => (Finset.mem_insert.mp he).elim h.apart (fun hh => h.second (Finset.mem_erase.mp hh).2)
lemma in3 : Θ ∉ insert Ξ (insert Λ (E.erase Δ)) := by
  intro he
  simp only [Finset.mem_insert] at he
  exact he.elim h.apart2 (fun hi => hi.elim h.apart1 (fun hh => h.last (Finset.mem_erase.mp hh).2))

lemma names : verts Ω = insert z (insert y (insert x (verts E))) := by
  have hbase : verts E = Δ ∪ verts (E.erase Δ) := by
    rw [←show verts (insert Δ (E.erase Δ)) = verts E from by rw [Finset.insert_erase h.old]]
    rw [verts,Finset.biUnion_insert];rfl
  rw [hbase]
  ext; simp [mint,verts,Finset.biUnion_insert];tauto

lemma size : (verts Ω).card = (verts E).card + 3 ∧ (Ω).card = E.card + 2 := by
  constructor
  · rw [h.names,Finset.card_insert_of_notMem (by simp [h.zx,h.zy,h.dz]),
      Finset.card_insert_of_notMem (by simp [h.xy.symm,h.dy]),Finset.card_insert_of_notMem h.dx]
  unfold mint
  rw [Finset.card_insert_of_notMem h.in3,Finset.card_insert_of_notMem h.in2,
    Finset.card_insert_of_notMem h.in1]
  have := Finset.card_erase_add_one h.old
  omega

lemma charge : bill Γ Ω = bill O E + 3 := by
  have hb : bill O E = 3 + bill O (E.erase Δ) := by
    have := Finset.add_sum_erase E (fee O) h.old
    rw [fee_mark (trio h.cu h.cv h.uv) h.red] at this
    exact this.symm
  have hA : fee Γ Θ = 2 := h.admiss.ordinary_fee (by simp [mint]) (by simp [mint])
  have hB : fee Γ Ξ = 2 := h.admiss.ordinary_fee (by simp [mint]) (by simp [mint])
  have hC : fee Γ Λ = 2 := h.admiss.ordinary_fee (by simp [mint]) (by simp [mint])
  have ho : bill Γ (E.erase Δ) = bill O (E.erase Δ) := by
    unfold mint
    rw [bill_unseen _ _ (fun he => h.last (Finset.mem_erase.mp he).2),
        bill_unseen _ _ (fun he => h.second (Finset.mem_erase.mp he).2),bill_unseen _ _ h.in1]
  change (∑ i ∈ insert Θ (insert Ξ (insert Λ (E.erase Δ))), fee Γ i) = _
  rw [Finset.sum_insert h.in3,Finset.sum_insert h.in2,Finset.sum_insert h.in1,hA,hB,hC]
  unfold bill at hb ho ⊢
  omega

lemma profit : pot Γ Ω = pot O E := by
  unfold pot potOn
  rw [h.size.1,h.charge,h.cost]
  omega

end Mint
end Liu757

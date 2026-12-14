module

public import OPL.Liu757.RelayAlign

@[expose] public section

/-!
# The ordinary arm and the two marked arms cannot survive in an exceptional piece
-/

namespace Liu757

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α] {O E D F G A B N M Q K H J : Family α} {P R S : Collection α}
  {U V T I W e f g : Finset α} {x y z : α} {k m r j : ℕ}



variable {a b : Frame α} {u v i l : α}


variable {Z : Finset α}


variable {C : Family α}


lemma Mint.apply_ih {c : α} (h : Mint O E c u v x y z) (ch : Challenge Q M)
    (hh : measure E + 5 < measure M) (h₀ : L O E = 0) (h₂ : pot O E = 2) :
    E.erase {c,u,v} ⊆ O := by
  have hg := ch.ih _ _ (by
    obtain ⟨h1,h2⟩ := h.size
    unfold measure at *
    omega) h.admiss h.piece
  exact (h.atom h₀ h₂ hg).2.2.1

namespace Relay
variable (h : Relay O E Q Z C x u v y z T e f g)
local notation "A₁" => anchor x u f
local notation "A₂" => anchor x v g
local notation "K₀" => carryOn E C f g
local notation "W₀" => carried E C x u v f g
local notation "J₀" => (oldLabel O K₀)
local notation "φ₀" => shiftArms x u v f g
include h

lemma mark_shape :
    ∃ a b : α, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ a ∉ e ∧ a ∈ f ∧ b ∈ f ∧
      A₁ = ({a,x,b} : Finset α) := by
  obtain ⟨a,ha,hn⟩ := Finset.not_subset.mp (h.off h.atU h.rimU h.atX h.rimX h.xu.symm)
  have ht := Finset.card_erase_add_one h.atU.tip
  have ht' := h.lin.card3 _ h.ordU
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp (show ((f.erase u).erase a).card = 1 by
    have := Finset.card_erase_add_one ha;omega)
  have hh : f.erase u = {a,b} := by rw [←Finset.insert_erase ha,hb]
  have hs := Finset.mem_erase.mp (show b ∈ (f.erase u).erase a from hb.symm ▸ Finset.mem_singleton_self b)
  have hx : x ∉ f.erase u := fun he => Finset.disjoint_left.mp h.fOff he h.xC
  exact ⟨a,b,hs.1.symm,fun he => hx (he ▸ ha),fun he => hx (he ▸ hs.2),hn,
    Finset.mem_of_mem_erase ha,Finset.mem_of_mem_erase hs.2,by rw [anchor,hh,Finset.insert_comm]⟩

lemma marked (hs : D ⊆ W₀) (hd : Piece D) (h1 : A₁ ∈ D) (h2 : A₂ ∈ D) :
    ¬ (pot J₀ D = 2 ∧ L J₀ D = 0) := by
  rintro ⟨hp,hq⟩
  obtain ⟨a,b,hab,hax,hbx,hae,haf,hbf,he⟩ := h.mark_shape
  have hu : u ∉ verts D := by
    intro hu
    obtain ⟨I,hI,hu⟩ := mem_verts.mp hu
    exact (h.rim' (hs hI) hu h.uC).2.1 rfl
  have hy : y ∉ verts D := by
    intro hy
    obtain ⟨I,hI,hy⟩ := mem_verts.mp hy
    exact (Finset.mem_sdiff.mp h.cenY).2 (h.rim' (hs hI) hy h.yC).1
  have hz : z ∉ verts D := by
    intro hz
    obtain ⟨I,hI,hz⟩ := mem_verts.mp hz
    exact (Finset.mem_sdiff.mp h.cenZ).2 (h.rim' (hs hI) hz h.zC).1
  have hM : Mint J₀ D a x b u y z := by
    refine ⟨h.ready.mono hs,hd,he ▸ h1,by rw [←he];exact h.no1,hax,hab,hbx.symm,
      hu,hy,hz,fun hh => (Finset.mem_sdiff.mp h.cenY).2 (hh ▸ h.rimU),
      fun hh => (Finset.mem_sdiff.mp h.cenZ).2 (hh.symm ▸ h.rimU),h.yz.symm,?_,?_⟩
    · intro I hI hi hx
      have hk := (Finset.mem_inter.mp (Finset.mem_inter.mp hI).2).2
      exact hae (h.atX.only (keep hk) hx ▸ hi)
    intro I hI hi hx
    obtain ⟨ho,hk⟩ := Finset.mem_inter.mp (Finset.mem_inter.mp hI).2
    have heq := linear_eq h.lin (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (keep hk)).1,ho⟩)
      h.ordU hi haf hx hbf hab
    exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_insert.mpr (Or.inl heq))
  have hu := hM.apply_ih h.toChallenge (by
    have := h.smaller.2
    have := Finset.card_le_card hs
    have := Finset.card_le_card (verts_mono hs)
    unfold measure at *
    omega) hq hp
  rw [←he] at hu
  exact h.no2 (hu (Finset.mem_erase.mpr ⟨h.unique.symm,h2⟩))

lemma powered (hs : D ⊆ W₀) (hd : Piece D) (h1 : A₁ ∈ D) (h2 : A₂ ∈ D) :
    debit J₀ W₀ ∅ C D ≤ 6 := by
  have hb := (h.stable hs hd).bound.resolve_right (fun hh => h.marked hs hd h1 h2 ⟨hh.1,hh.2.1⟩)
  have hr := roll_score hs (layout J₀ D) (chosen J₀ D).1
    (fun _ hi => ⟨(chosen_scored hi).2,h.travel (chosen_scored hi).1⟩)
  change 3 * L J₀ D ≤ _ at hr
  unfold excess at hb
  unfold debit
  omega

end Relay
end Liu757

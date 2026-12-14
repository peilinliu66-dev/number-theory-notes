module

public import OPL.Liu757.Blocks
public import OPL.Erdos757.ConjectureA

@[expose] public section

/-!
# Arithmetic and transversal interfaces for Erdős 757
Peilin Liu's two forbidden configurations, combined with the OPL
progression reduction and upper bound. The branch accepting BareGoal
is an interface, not an unconditional proof of the result.
-/

namespace Liu757

open OpenProblemsLab.HY
open OpenProblemsLab.E757.LowerBound OpenProblemsLab.E757.ConjA
open OpenProblemsLab.E757.EightN

theorem apEdges_inQ {F : Finset ℝ} (h : Is45 (F : Set ℝ)) :
    InQ (apEdges F) :=
  ⟨(apEdges_inC h).l3, (apEdges_inC h).f7, apEdges_Q8Free h,
    fun _ he hn => card_add_two_le h he hn⟩

theorem conjectureASet_of_no_first (hn : ∀ E : Family ℝ, First E → False) :
    ConjectureASet := by
  intro F h
  have hQ := apEdges_inQ h
  have hv : verts (apEdges F) ⊆ F := by
    intro x hx
    obtain ⟨e,he,hxe⟩ := mem_verts.mp hx
    exact (apEdges_spec he).1 hxe
  obtain ⟨T,_,ht,hb⟩ := (priced_of_no_first hn hQ).ground hQ.clean hv
  exact ⟨T,ht,hb⟩

theorem conjectureASet_of_bareGoal (hb : BareGoal ℝ) : ConjectureASet :=
  conjectureASet_of_no_first (fun E h =>
    h.fail (Priced.of_ptwo (hb E h.hQ h.piece (bare_of_notCheap h.notCheap)) h.hQ h.piece.ne))

theorem exact_of_bareGoal (hb : BareGoal ℝ) :
    sSup {c : ℝ | Erdos757.IsAdmissible c} = (5 : ℝ) / 9 :=
  sSup_eq_five_ninths_of_conjectureASet (conjectureASet_of_bareGoal hb)

end Liu757

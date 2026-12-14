"""Generate explicit Lean proof terms checking Peilin Liu's Q_8 test.
Only Lean verifies coverage via rcases and certificates via linear_combination.
No Python or generated auxiliary binary is needed to compile the proof.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path
from functools import lru_cache

E=[(6,0,1),(6,2,3),(6,4,5),(7,1,2),(7,3,4),(7,5,0)]
def row(L,R): return [Q(L.count(i)-R.count(i)) for i in range(8)]
def eq(e,i):
    x=E[e][i]
    y,z=[j for j in E[e] if j!=x]
    return f'2 * g {x} = g {y} + g {z}'
def disj(e): return ' ∨ '.join(eq(e,i) for i in range(3))
bad=[((i,j),row([i],[j])) for i,j in combinations(range(8),2)]
bad += [((a,b,c,d),row([a,b],[c,d])) for a,b,c,d in permutations(range(8),4) if a<b and c<d and a<c]

def rref(idx):
    K={}
    for j,i in enumerate(idx):
        x=E[j][i]
        r=row([x,x],[y for y in E[j] if y!=x])+[Q(int(j==k)) for k in range(len(idx))]
        for p,s in sorted(K.items()):
            if r[p]: r=[a-r[p]*b for a,b in zip(r,s)]
        p=next((k for k,w in enumerate(r[:8]) if w),None)
        if p is not None: K[p]=[w/r[p] for w in r]
    return sorted(K.items())
@lru_cache(None)
def relation(idx):
    K=rref(idx)
    for names,R in bad:
        r=R+[Q(0)]*len(idx)
        for p,s in K:
            if r[p]: r=[a-r[p]*b for a,b in zip(r,s)]
        if any(r[:8]): continue
        coefs=[-c for c in r[8:]]
        comb=' + '.join(f'({c}) * h{k+1}' for k,c in enumerate(coefs) if c)
        if len(names)==2:
            return f'exact hg.ne (by decide : ({names[0]} : Fin 8) ≠ {names[1]}) (by linear_combination {comb})'
        return 'exact hws '+' '.join(map(str,names))+' (by decide)'*4+f' (by linear_combination {comb})'
    return None

def tree(idx):
    proof=relation(idx)
    if proof: return [proof]
    assert len(idx)<6
    i=len(idx)+1
    out=[f'rcases h{i} with h{i} | h{i} | h{i}']
    for a in range(3):
        child=tree(idx+(a,))
        out+=['· '+child[0]]+['  '+b for b in child[1:]]
    return out

prefix="""module

public import OPL.Erdos757.LowerBound

@[expose] public section

/-!
# The eight-point obstruction in the progression hypergraph

This is the Q₈ row-span exclusion from Peilin Liu, *Five ninths*, §1.
The template and the arithmetic argument are Liu's; the input reduction
uses OPL / Christopher Gilson's 'ap3' and 'weakSidon'.
The nine branches are split by the middle of each of the first two
spokes. A leaf closes as soon as a forbidden relation is available.
The 3⁶ possibilities include all 95 with different middles. Cases with
the same middle on two edges are also included, not assumed away.
The proof is ordinary kernel-checked Lean, with no external oracle.
-/

namespace Liu757

open OpenProblemsLab.E757.LowerBound

def Q8Free {α : Type*} [DecidableEq α] (E : Finset (Finset α)) : Prop :=
  ∀ g : Fin 8 → α, Function.Injective g →
    ¬ (({g 6, g 0, g 1} : Finset α) ∈ E ∧ ({g 7, g 1, g 2} : Finset α) ∈ E ∧
      ({g 6, g 2, g 3} : Finset α) ∈ E ∧ ({g 7, g 3, g 4} : Finset α) ∈ E ∧
      ({g 6, g 4, g 5} : Finset α) ∈ E ∧ ({g 7, g 5, g 0} : Finset α) ∈ E)

set_option maxHeartbeats 15000000
set_option Elab.async false
set_option linter.unusedVariables false

private def Weak8 (g : Fin 8 → ℝ) : Prop :=
  ∀ a b c d : Fin 8, a ≠ b → c ≠ d → a ≠ c → a ≠ d → g a + g b = g c + g d → False
"""
body=[prefix]
for idx in product(range(3),repeat=2):
    name='q8case'+''.join(map(str,idx))
    body.append(f'private lemma {name} (g : Fin 8 → ℝ) (hg : Function.Injective g) (hws : Weak8 g)')
    for j in range(6):
        body.append(f'    (h{j+1} : '+(eq(j,idx[j]) if j<2 else disj(j))+')'+(' : False := by' if j==5 else ''))
    body.extend('  '+x for x in tree(idx))
    body.append('')
body.append("""theorem apEdges_Q8Free {F : Finset ℝ} (h : Is45 (F : Set ℝ)) :
    Q8Free (apEdges F) := by
  intro g hg ⟨e1, e4, e2, e5, e3, e6⟩
  obtain ⟨h1, m6, m0, m1⟩ := ap3 e1 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h2, -, m2, m3⟩ := ap3 e2 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h3, -, m4, m5⟩ := ap3 e3 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h4, m7, -, -⟩ := ap3 e4 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h5, -, -, -⟩ := ap3 e5 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h6, -, -, -⟩ := ap3 e6 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  have hm : ∀ i, g i ∈ F := by intro i; fin_cases i <;> assumption
  have hw : Weak8 g := by
    intro a b c d hab hcd hac had hs
    rcases weakSidon h (hm a) (hm b) (hm c) (hm d) (hg.ne hab) (hg.ne hcd) hs with
      ⟨e, -⟩ | ⟨e, -⟩
    · exact hac (hg e)
    · exact had (hg e)
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2""")
for i,j in product(range(3),repeat=2): body.append(f'  · exact q8case{i}{j} g hg hw h1 h2 h3 h4 h5 h6')
body.append('\nend Liu757\n')
Path(__file__).resolve().parents[1].joinpath('OPL/Liu757/Q8.lean').write_text('\n'.join(body))
print('Leaf certificates:',sum('linear_combination' in l for l in body))

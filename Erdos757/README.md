# Erdős #757: the sharp constant is 5/9

Lean 4 formalization of the sharp bound in [Erdős problem 757](https://www.erdosproblems.com/757). The lower-bound proof follows Peilin Liu's *Five ninths for Sidon subsets of (4,5)-sets* and the inequality in the supplementary Theorem 1. The upper bound is the existing Open Problems Lab formalization. This repository is a proof project, not an application for an award.

For every **finite** set of real numbers for which each four-element subset determines at least five positive distances, one can retain at least five ninths of the elements in a Sidon set. The summands in the Sidon condition need not be distinct. The statement covers sets of fewer than four points as well. No larger constant works for all inputs.

## Main declarations

In [OPL/Liu757/Final.lean](OPL/Liu757/Final.lean), namespace `Liu757`:

```lean
theorem five_ninths : Erdos757.IsAdmissible ((5 : ℝ) / 9)
theorem erdos_757 :
    sSup {c : ℝ | Erdos757.IsAdmissible c} = (5 : ℝ) / 9
```

Neither theorem has hypotheses. See the original definitions in [Statement.lean](OPL/Erdos757/Statement.lean). The bound `11 ≤ (B - B).ncard` counts five positive differences, their negatives and zero. [Verify757.lean](Verify757.lean) is a separate client: it spells out the conditions on sets, sums and cardinalities, checks definitional agreement, and uses the two final theorems at those types. No import from the proof library back to this client is needed.

## Build and verify

Use Lean and Mathlib **v4.36.0**. The Lean toolchain file and Lake manifest pin the versions. Run the following in the directory containing this README and `lakefile.toml`, with Elan, Git, and access to the packages or a suitable local cache:

```sh
lake exe cache get
lake build
lake env lean OPL/Liu757/Final.lean
lake env lean Verify757.lean
lake env lean Audit757.lean
```

In place of the first command, `sh cache757.sh` fetches a smaller Mathlib cache for the imports in this project. A targeted build is `lake build OPL.Liu757.Final`. Ordinary style warnings are not proof holes. The checked-in sources require neither Python nor a generated proof oracle. The optional [generator](tools/genQ8.py) only regenerates the Lean source of the Q₈ test; it is not run by Lake.

The recorded outputs are [AXIOMS757.log](AXIOMS757.log), [VERIFY757.log](VERIFY757.log) and [verified757.log](verified757.log), respectively. For the final two declarations:

```text
'Liu757.five_ninths' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu757.erdos_757' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Proof map

1. [Q8.lean](OPL/Liu757/Q8.lean) proves `apEdges_Q8Free`. Lean branches over the possible middle elements of the six arithmetic progressions. Prefixes are closed by explicit linear combinations, injection and the weak Sidon property. The proof does not assume that an external list of surviving assignments was exhaustive.
2. [Core.lean](OPL/Liu757/Core.lean) defines `InQ` and the least transversal size `τ`. [Bridge.lean](OPL/Liu757/Bridge.lean) combines the Q₈ exclusion with the OPL progression lemmas, including the F₇ exclusion, to obtain `apEdges_inQ`.
3. [Prescription.lean](OPL/Liu757/Prescription.lean) states `PropFour` for marked pieces and gives the induction on the number of vertices plus the number of edges. In the proof of Proposition 4, singleton edges are dealt with before using the degree counts; see [Cost.lean](OPL/Liu757/Cost.lean). Admissibility of the piece **before** changing the mark is included in `Challenge` and passed through `Risk` to [Glow.lean](OPL/Liu757/Glow.lean).
4. The proof excludes a first failure via `Failure.braces`, `Braces.dart`, `Dart.glow`, `Glow.marina`, `Marina.quay` and `Quay.impossible`. The test in [Sources.lean](OPL/Liu757/Sources.lean) retains the exceptional possibility that the degree-three vertex is the centre of an ordinary F₇. The later arguments do not assume this exception away. See also [NoRibbon.lean](OPL/Liu757/NoRibbon.lean), [WheelExclusion.lean](OPL/Liu757/WheelExclusion.lean) and [LastHarbor.lean](OPL/Liu757/LastHarbor.lean). The last rank argument uses a finite minimum over actual subfamilies, as defined in [RailRank.lean](OPL/Liu757/RailRank.lean).
5. In [Final.lean](OPL/Liu757/Final.lean), `propositionFour` and `transversal_bound` are stated for finite families over an infinite ambient type with decidable equality, in particular the reals. The second gives `9 * τ E ≤ 3 * (verts E).card + E.card` for `InQ E`. The support of the progression family is contained in the input set, including when isolated points are present. This yields `conjectureASet` without an extra hypothesis. It is the **set form**, not the more general OPL conjecture for every abstract family in class C. [ConjectureA.lean](OPL/Erdos757/ConjectureA.lean) supplies the transfer to actual Sidon subsets, and [FiveNinths.lean](OPL/Erdos757/FiveNinths.lean) supplies sharpness.

## Credits and scope of changes

- Lower-bound mathematics: Peilin Liu, [Five ninths for Sidon subsets of (4,5)-sets](https://github.com/peilinliu66-dev/number-theory-notes/blob/db012ce289bc6803402d1827601ba7cb976285fb/JSP-000621.pdf), Proposition 4, and the supplementary transversal argument. The new Lean development is under `OPL/Liu757/`; it was produced with OpenAI AI assistance.
- [Open Problems Lab / Christopher Gilson](https://github.com/kyleglsn22-spec/Erdos757-palomar/tree/0e256b516bda5c2f4c2b18f5b81cbc39dfc8e7c8): the retained modules under `OPL/Erdos757/` and `OPL/HenningYeo/`, including the upper bound and the progression transfer. The existing upper construction is credited in the [upstream README](README-OPL.md) to an anonymous reader. That README describes the full earlier upstream project, not the new theorem or this reduced build. The Lake configuration retains the necessary library rather than unrelated contest targets, and a selective Mathlib import list replaces the umbrella import. The statement definitions are unchanged.
- Problem definitions: [The Formal Conjectures Authors](https://github.com/google-deepmind/formal-conjectures/blob/40e7c98697de6f66b8cbdbf641749ab39ed9c152/FormalConjectures/ErdosProblems/757.lean), Apache-2.0; see the source attribution in Statement.lean. The imported OPL code is provided under [Apache-2.0](LICENSE).


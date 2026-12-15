# Erdős Problem 323 / JSP-000269: Lean 4 formalization

This project proves the affirmative statements of both principal parts of
[Erdős Problem 323](https://www.erdosproblems.com/323). The original counting
function permits zero and counts distinct values up to and including the input.
The main theorem is `JSP269.erdos_323`; `VerifyFinal.lean` restates the original
counting function independently and checks both conclusions and their axioms.
It does not address the separate density-zero variant.

## Reproduce

Install Lean with elan and run these commands from this directory:

```sh
bash bootstrap-upstream.sh
lake exe cache get $(cat mathlib-base.txt) $(cat mathlib-vojta.txt)
lake build JSP269.Solution
lake env lean VerifyFinal.lean
```

The Lean toolchain and Mathlib revision are fixed by the tracked lockfiles.
The bootstrap script copies the OAI source at the exact public upstream commit;
no global copy or untracked modification of OAI is required.

## Sources and acknowledgments

The project builds on Peilin Liu's mathematical submission and existing
Lean groundwork, with additional formalization by OpenAI Dot. The upstream
arithmetic Jacobian results are from
[OpenAI Math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI).
The independent problem statement is adapted from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/40e7c98697de6f66b8cbdbf641749ab39ed9c152/FormalConjectures/ErdosProblems/323.lean);
see LICENSE-FormalConjectures. Source-level attributions are retained.

# Schur triple removal in integer intervals and a Behrend lower bound

For every η > 0 there exists ε > 0 such that a subset of [1,N] with at most εN² ordered solutions to x + y = z can be made sum-free by deleting at most ηN elements, for every positive integer N. For arbitrarily large N, some sets with at most N solutions still require at least N exp(−C√log N) deletions for an absolute C > 0.

Repeated summands count. The two bounds leave open the inverse logarithmic rate in Green’s problem 8.

## Argument

Translate a maximal family of coordinatewise disjoint solutions into edge-disjoint triangles in a tripartite graph and apply triangle removal. For the lower bound take a progression-free set S in [2n,3n) and adjoin its doubles. Every solution then has the form x + x = 2x. The pairs are disjoint and each forces a deletion. This argument works directly in an integer interval.

## Statements

| Formal Conjectures | Lean declaration in this project |
| --- | --- |
| [`Green8.green_8.variants.behrend_lower`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/GreensOpenProblems/8.lean#L112-L116) | `Green8Behrend.green_8.variants.behrend_lower` |
| [`Green8.green_8.variants.qualitative`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/GreensOpenProblems/8.lean#L95-L97) | `Green8Qualitative.green_8.variants.qualitative` |

## Sources and related formalizations

- Ben Green, [A Szemerédi-type regularity lemma in abelian groups, with applications](<https://arxiv.org/abs/math/0310476>). Corollary 1.6 and Section 7.
- Felix A. Behrend, [On sets of integers which contain no three terms in arithmetical progression](<https://doi.org/10.1073/pnas.32.12.331>). Progression-free sets, via Mathlib.
- Daniel Král’, Oriol Serra, Lluís Vena, [A combinatorial proof of the Removal Lemma for Groups](<https://arxiv.org/abs/0804.4847>). Triangle removal argument.

- [google-deepmind](<https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/GreensOpenProblems/8.lean>) · Definitions and statements adapted from The Formal Conjectures Authors under Apache 2.0. The README links each target at the revision used for the type checks. The Lean headers record source revisions.
- [ChironTheCentaur](<https://github.com/ChironTheCentaur/formal-conjectures-proofs/blob/7d4eaab86231d7713825c2097e1280beb2075930/FormalConjecturesProofs/Erdos748CameronErdosFC.lean#L1031>) · The internal schur_removal lemma already gives a qualitative removal result after a threshold adjustment.
- [ChironTheCentaur](<https://github.com/ChironTheCentaur/formal-conjectures-proofs/blob/1b6a767a78688d7b6eec732ea62e65cc127d3fb7/FormalConjecturesProofs/Erdos877MaximalSumFreeFC.lean#L2129>) · The internal green_sumfree_removal lemma also overlaps the qualitative statement. The second selected theorem here is a quantitative lower bound.

## Verification

Run the following commands in this directory with the pinned Lean toolchain.

```sh
lake exe cache get
lake --wfail build Solution
lake build Challenge
```

[Challenge](Challenge.lean) leaves each selected theorem as a placeholder. The [proof](Solution.lean) builds separately. [Comparator](comparator.json) selects the declarations listed above and permits only `propext`, `Classical.choice` and `Quot.sound`.

## Attribution

MelQiao directed the project. OpenAI Codex wrote the new Lean proofs, adapted source material, checked the declarations and prepared the project files and metadata. Codex agents reviewed the component proofs. The packaged statements and solutions were checked against the upstream types in separate Lean imports. No human review is claimed.

See [formalization.yaml](formalization.yaml) for provenance and [LICENSE](LICENSE) for the Apache 2.0 terms.

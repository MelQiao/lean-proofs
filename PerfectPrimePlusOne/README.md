# Perfect one-factorizations of complete graphs of order one more than an odd prime

For every odd prime p there is a proper edge colouring of the complete graph on p + 1 vertices in p colours such that any two colour classes have connected union. Each colour class is a perfect matching, so each such union is a Hamiltonian cycle.

This covers the prime-plus-one family, including p = 3. The general perfect one-factorization conjecture remains outside the scope.

## Argument

Label the vertices by the prime field and one additional point. Colour a finite edge by the sum of its ends and the edge from the extra point to x by 2x. This relabels the classical construction. The two associated reflections compose to a nonzero translation. Its orbit and the edges at the extra point establish connectivity.

## Statements

| Formal Conjectures | Lean declaration in this project |
| --- | --- |
| [`OneFactorization.perfect_one_factorization_conjecture.variants.prime_add_one`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/OneFactorization.lean#L115-L117) | `PerfectPrimePlusOne.perfect_one_factorization_conjecture.variants.prime_add_one` |

## Sources and related formalizations

- W. D. Wallis, Wallis, One-Factorizations (1997). Chapter 16.
- [GK construction of perfect one-factorizations (P1FfamiliesJCTA)](<https://users.monash.edu.au/~iwanless/papers/P1FfamiliesJCTA.pdf#page=3>). Section 1.1, GK construction.

- [google-deepmind](<https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/OneFactorization.lean>) · Definitions and statements adapted from The Formal Conjectures Authors under Apache 2.0. The README links each target at the revision used for the type checks. The Lean headers record source revisions.
- [lefttosolve2](<https://github.com/lefttosolve2/open-math-agents/blob/d759ab3b5eb692f23abd56a87f1004656cf2478a/reductions/wp-perfect-1-factorization-conjecture.R1.H2.R2.lean#L548>) · The cyclic_family construction in Open Math Agents already captures the core family. Here the result uses the Formal Conjectures edge-colouring and graph connectivity definitions.
- [lefttosolve2](<https://github.com/lefttosolve2/open-math-agents/blob/1fda747d39831611e3fbb0497086f3cde310b85b/reductions/wp-perfect-1-factorization-conjecture.R1.lean#L49>) · Related cut criterion for connectivity.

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

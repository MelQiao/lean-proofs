# Unit distances among disjoint translates of a planar convex set

Take n pairwise disjoint translates of a single nonempty compact convex set in the Euclidean plane. Count unordered pairs whose minimum distance is one. The supremum over all such configurations is O(n^(4/3)), uniformly in the convex set. The set may be a point or a segment.

This is the Erdős–Pach upper bound. The lower bounds for problem 956 are separate results.

## Argument

The displacement between centres lies on the boundary of the difference body enlarged by the unit disk. A packing argument splits the centres into at most 26 classes. Within each class the relevant upper boundary curves cross at most once per pair. The crossing estimate and an endpoint count give 131 n^(4/3) for n ≥ 1. The proof adapts Ryan Bethencourt’s crossing tools from the point case.

## Statements

| Formal Conjectures | Lean declaration in this project |
| --- | --- |
| [`Erdos956.erdos_956.variants.erdos_pach_upper`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/956.lean#L123-L125) | `Erdos956Upper.erdos_956.variants.erdos_pach_upper` |

## Sources and related formalizations

- Paul Erdős, János Pach, [Variations on the theme of repeated distances](<https://doi.org/10.1007/BF02122780>). 1990, upper bound for disjoint translates.
- [Erdős problem 956](<https://www.erdosproblems.com/956>). Upper bound.

- [google-deepmind](<https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/956.lean>) · Definitions and statements adapted from The Formal Conjectures Authors under Apache 2.0. The README links each target at the revision used for the type checks. The Lean headers record source revisions.
- [rbethencourt](<https://github.com/rbethencourt/erdos-1085-unit-distances-proof/tree/4b7cb0ba0856dcfec5817d2fc30ac48b666b3968>) · Three modules adapt Ryan Bethencourt’s crossing machinery under Apache 2.0. File headers record the changes.
- [Palomar entry](<https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-04-000008&version=1>) · The selected results there concern lower bounds.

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

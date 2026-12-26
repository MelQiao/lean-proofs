# A linear lower bound on the pathwidth of cubic graphs

For infinitely many positive integers n there is a simple 3-regular graph on n vertices whose pathwidth is at least 0.082n. The pathwidth minimises the largest bag size minus one over path decompositions.

Every vertex has degree exactly three. Existence is asserted on unbounded orders only.

## Argument

The proof uses three bipartite perfect matchings and counts the cuts bisecting one side. Switching removes parallel edges. A path decomposition induces a cut by median incidence times, and crossing edges then force a large bag. The construction achieves exact regularity in the formulation requested by Formal Conjectures. Fomin and Høie attribute the bound for graphs of maximum degree three to work of Bezrukov and coauthors.

## Statements

| Formal Conjectures | Lean declaration in this project |
| --- | --- |
| [`CubicPathwidth.cubic_pathwidth.variants.lower_bound`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/CubicPathwidth.lean#L103-L106) | `CubicPathwidthLower.cubic_pathwidth.variants.lower_bound` |

## Sources and related formalizations

- F. V. Fomin, K. Høie, [Pathwidth of cubic graphs and exact algorithms](<https://doi.org/10.1016/j.ipl.2005.10.012>). Page 195, lower bound.

- [google-deepmind](<https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/CubicPathwidth.lean>) · Definitions and statements adapted from The Formal Conjectures Authors under Apache 2.0. The README links each target at the revision used for the type checks. The Lean headers record source revisions.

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

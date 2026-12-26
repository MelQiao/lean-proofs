# An exponential bound for density stability on binary subspaces

Fix 0 < ε < 1 and B = 2^(125/ε³). For n > B and any set A in the binary vector space of dimension n, there is a positive-dimensional linear subspace V of codimension at most B such that the relative densities of A on V and on each linear hyperplane of V differ by at most ε.

This is the exponential variant of Green's problem 89. It does not give the polynomial bound asked for in the main question.

## Argument

Green credits the exponential estimate to Freddie Manners. We did not locate the full argument. The present proof partitions densities into levels and recursively enlarges linear spans using representatives of dense cosets. Each binary hyperplane has two equal-sized cosets. Their density estimates give a two-sided bound. Neither the explicit constants nor this argument are attributed to Manners.

## Statements

| Formal Conjectures | Lean declaration in this project |
| --- | --- |
| [`Green89.green_89.variants.exponential`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/GreensOpenProblems/89.lean#L164-L167) | `Green89Exponential.green_89.variants.exponential` |

## Sources and related formalizations

- Ben Green, [100 Open Problems](<https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=42>). Problem 89, exponential estimate credited to Freddie Manners.
- Ben Green, Tom Sanders, [Fourier uniformity on subspaces](<https://arxiv.org/abs/1510.08739>). Discussion of Manners' bound.

- [google-deepmind](<https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/GreensOpenProblems/89.lean>) · Definitions and statements adapted from The Formal Conjectures Authors under Apache 2.0. The README links each target at the revision used for the type checks. The Lean headers record source revisions.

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

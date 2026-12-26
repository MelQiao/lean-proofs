# The Davenport constant of a product of two cyclic groups

For positive integers m and n with m dividing n, the Davenport constant of Cₘ × Cₙ equals m + n − 1. This is the least length forcing a nonempty zero-sum subsequence in every sequence of at least that length. Repetitions are allowed.

The equality includes m = 1 and the trivial group. The rank-three problem remains outside the scope.

## Argument

Chevalley–Warning produces zero-sum blocks modulo a prime. Strong induction on the first modulus gives the upper bound and a witness for the defining infimum. Repeating the two coordinate generators m − 1 and n − 1 times gives the lower bound. The proof converts selected indices to sublists while retaining repeated values.

## Statements

| Formal Conjectures | Lean declaration in this project |
| --- | --- |
| [`DavenportConstantRankThree.davenport_constant_rank_three.variants.rank_two`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/DavenportConstantRankThree.lean#L103-L106) | `DavenportRankTwo.davenport_constant_rank_three.variants.rank_two` |

## Sources and related formalizations

- John E. Olson, [A combinatorial problem on finite Abelian groups, II](<https://doi.org/10.1016/0022-314X(69)90037-7>). Corollary 1.1.

- [google-deepmind](<https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/DavenportConstantRankThree.lean>) · Definitions and statements adapted from The Formal Conjectures Authors under Apache 2.0. The README links each target at the revision used for the type checks. The Lean headers record source revisions.
- [manthedan](<https://github.com/manthedan/lonely-runner-formal/blob/4e96069969e18d8c33ce60f6c7a7a7c1615c28e1/uniform-count/Solution.lean#L101>) · Daniel Dubats’ plane_disjoint at ℓ = 1 implies the upper bound. This project also proves the matching lower bound, the sublist conversion and the minimum equality.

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

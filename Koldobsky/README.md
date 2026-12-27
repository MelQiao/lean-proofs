# Lower and upper bounds in the discrete slicing problem

For a compact origin-symmetric convex body K in dimension n ≥ 2 whose integer points span the ambient space, compare the lattice point count in K with the count in a central hyperplane section multiplied by vol(K)^(1/n). Some bodies require a factor at least n/(2e) for every section. For every admissible body some section suffices with a factor C n³(log n)² for an absolute C.

This project proves the two bounds above for the standard integer lattice. It does not prove a linear upper bound. Both results overlap with KiwiLean R193, as detailed below.

## Argument

The lower bound uses the unit cross-polytope. The upper proof adapts a lattice argument inspired by Regev. Intermediate bounds give an n³ factor, but the selected statement retains the logarithm in the Freyer–Henk corollary. No priority claim is made for removing the logarithm.

## Statements

| Formal Conjectures | Lean declaration in this project |
| --- | --- |
| [`KoldobskyDiscreteSlicing.koldobsky_discrete_slicing_lower_bound`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/KoldobskyDiscreteSlicing.lean#L128-L138) | `KoldobskyLower.koldobsky_discrete_slicing_lower_bound` |
| [`KoldobskyDiscreteSlicing.koldobsky_discrete_slicing_freyer_henk`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/KoldobskyDiscreteSlicing.lean#L148-L158) | `KoldobskyUpper.koldobsky_discrete_slicing_freyer_henk` |

## Sources and related formalizations

- Matthew Alexander, Martin Henk, Artem Zvavitch, [A discrete version of Koldobsky's slicing inequality](<https://arxiv.org/abs/1511.02702>). Unit cross-polytope example, pp. 7 and 11.
- Ansgar Freyer, Martin Henk, [Polynomial bounds in Koldobsky's discrete slicing problem](<https://arxiv.org/abs/2303.15976>). Corollary 1.2.
- Oded Regev, [A note on Koldobsky's lattice slicing inequality](<https://arxiv.org/abs/1608.04945>). Theorem 3.1.

- [google-deepmind](<https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/KoldobskyDiscreteSlicing.lean>) · Definitions and statements adapted from The Formal Conjectures Authors under Apache 2.0. The README links each target at the revision used for the type checks. The Lean headers record source revisions.
- [lluiseriksson](<https://github.com/lluiseriksson/koldobsky-discrete-slicing-bounds/tree/57401252b8415094efb7c86d0e15d93f6efa2868>) · The accompanying manuscript states a cubic estimate. Its Lean files concern auxiliary discrete results.

KiwiLean R193 covers both bounds in a more general setting. This comparison is based on the linked source files. This project neither imports nor rebuilds KiwiLean.

- [`KiwiLean.R193.discreteSlicingLowerBound_real`](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/e89d4a3912c078e21f8fd5851885930fe3a0ffa6/formalization/KiwiLean/R193DiscreteSlicingLower.lean#L667-L679) gives the same n/(2e) obstruction for the unit cross-polytope when the codimension is one. Its statement uses finite sets of lattice points in real coordinates.
- [`KiwiLean.R193ReverseVolumeSupplier.lattice_slice`](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/e89d4a3912c078e21f8fd5851885930fe3a0ffa6/formalization/KiwiLean/R193ReverseVolumeSupplier.lean#L32-L43) gives a stronger linear factor of 6 · 2¹⁶ n for the standard lattice in codimension one, by the definition of [`latticeVolumeScale`](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/e89d4a3912c078e21f8fd5851885930fe3a0ffa6/formalization/KiwiLean/R193ArbitraryModerate.lean#L32-L35). Its interior assumption follows here because K contains the symmetric convex hull of a basis of lattice points. The linear bound implies the stated Freyer–Henk estimate for n ≥ 2.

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

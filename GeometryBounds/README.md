# Planar distances and lattice sections in discrete geometry

We formalize five statements about extremal counts in Euclidean space. Among n disjoint translates of one nonempty compact convex set in the plane, at most O(n^(4/3)) pairs have minimum distance one. For planar n-point sets, the minimum possible size of a largest distinct-distance subset is O(n^(1/2 − δ)) for some fixed δ > 0, ruling out an exponent tending to 1/2. For origin-symmetric convex bodies in dimension n ≥ 2 whose integer points span the space, the discrete slicing factor admits a linear lower bound and an O(n³(log n)²) upper bound.

## Unit distances among disjoint translates of a planar convex set

Take n pairwise disjoint translates of a single nonempty compact convex set in the Euclidean plane. Count unordered pairs whose minimum distance is one. The supremum over all such configurations is O(n^(4/3)), uniformly in the convex set. The set may be a point or a segment.

This is the Erdős–Pach upper bound. The lower bounds for problem 956 are separate results.

### Argument

The displacement between centres lies on the boundary of the difference body enlarged by the unit disk. A packing argument splits the centres into at most 26 classes. Within each class the relevant upper boundary curves cross at most once per pair. The crossing estimate and an endpoint count give 131 n^(4/3) for n ≥ 1. The proof adapts Ryan Bethencourt’s crossing tools from the point case.

### Statements

| Formal Conjectures | Lean declaration in this project |
| --- | --- |
| [`Erdos956.erdos_956.variants.erdos_pach_upper`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/956.lean#L123-L125) | `Erdos956Upper.erdos_956.variants.erdos_pach_upper` |

### Sources and related formalizations

- Paul Erdős, János Pach, [Variations on the theme of repeated distances](<https://doi.org/10.1007/BF02122780>). 1990, upper bound for disjoint translates.
- [Erdős problem 956](<https://www.erdosproblems.com/956>). Upper bound.

- [google-deepmind](<https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/956.lean>) · Definitions and statements adapted from The Formal Conjectures Authors under Apache 2.0. The README links each target at the revision used for the type checks. The Lean headers record source revisions.
- [rbethencourt](<https://github.com/rbethencourt/erdos-1085-unit-distances-proof/tree/4b7cb0ba0856dcfec5817d2fc30ac48b666b3968>) · Three modules adapt Ryan Bethencourt’s crossing machinery under Apache 2.0. File headers record the changes.
- [Palomar entry](<https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-04-000008&version=1>) · The selected results there concern lower bounds.

## A fixed exponent saving for distinct-distance subsets in the plane

For each n-point configuration in the plane, take the largest size of a subset in which different unordered pairs have different distances. Let F₂(n) be the minimum of this size over configurations. There exists a fixed δ > 0 such that F₂(n) = O(n^(1/2 − δ)). Consequently F₂(n) cannot eventually equal n^(1/2 − o(1)).

The exponent statement follows from the planar upper bound. The precise order of growth and the higher-dimensional cases remain outside the scope.

### Argument

The construction selects exactly n points in a Minkowski grid for every sufficiently large n. Each distance on the chosen subset accounts for at most two ordered pairs. Applying the sieve above its threshold and a direct estimate below it gives the required bound. The final step translates these estimates through the maximum and minimum in the definition of F₂. Solution/NOTICE details the adapted Lean sources.

### Statements

| Formal Conjectures | Lean declaration in this project |
| --- | --- |
| [`Erdos1208.erdos_1208.variants.upper_bound_plane_lpz`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/1208.lean#L158-L161) | `LPZPlane.erdos_1208.variants.upper_bound_plane_lpz` |
| [`Erdos1208.erdos_1208.variants.planar_exponent`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/1208.lean#L95-L98) | `LPZPlane.erdos_1208.variants.planar_exponent` |

### Sources and related formalizations

- Sungchul Lee, Cosmin Pohoata, Daniel G. Zhu, [The Minkowski grid has robustly many repeated distances](<https://arxiv.org/abs/2607.05374v1>). Corollary 3(3), planar case.

- [google-deepmind](<https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/1208.lean>) · Definitions and statements adapted from The Formal Conjectures Authors under Apache 2.0. The README links each target at the revision used for the type checks. The Lean headers record source revisions.
- [Drag0ndddd1118](<https://github.com/Drag0ndddd1118/jsp-001012-formalization/tree/2d0d10be8137304330039c548106545db0ddd2e4>) · Qin Zhao’s Lean work on problem 1207 provides grid construction, number field, lattice, parameter selection and sieve arguments.
- [n-yamaguchi-0729](<https://github.com/n-yamaguchi-0729/SawinTotallyRealTowers/tree/0301b51ee19870f9d9483bae163d847049eda631>) · Naganori Yamaguchi’s tower development is included via Qin Zhao’s project. The Apache 2.0 notices and adjustments are recorded in Solution/NOTICE.

## Lower and upper bounds in the discrete slicing problem

For a compact origin-symmetric convex body K in dimension n ≥ 2 whose integer points span the ambient space, compare the lattice point count in K with the count in a central hyperplane section multiplied by vol(K)^(1/n). Some bodies require a factor at least n/(2e) for every section. For every admissible body some section suffices with a factor C n³(log n)² for an absolute C.

This project proves the two bounds above for the standard integer lattice. It does not prove a linear upper bound. Both results overlap with KiwiLean R193, as detailed below.

### Argument

The lower bound uses the unit cross-polytope. The upper proof adapts a lattice argument inspired by Regev. Intermediate bounds give an n³ factor, but the selected statement retains the logarithm in the Freyer–Henk corollary. No priority claim is made for removing the logarithm.

### Statements

| Formal Conjectures | Lean declaration in this project |
| --- | --- |
| [`KoldobskyDiscreteSlicing.koldobsky_discrete_slicing_lower_bound`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/KoldobskyDiscreteSlicing.lean#L128-L138) | `KoldobskyLower.koldobsky_discrete_slicing_lower_bound` |
| [`KoldobskyDiscreteSlicing.koldobsky_discrete_slicing_freyer_henk`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/KoldobskyDiscreteSlicing.lean#L148-L158) | `KoldobskyUpper.koldobsky_discrete_slicing_freyer_henk` |

### Sources and related formalizations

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

MelQiao directed the project. OpenAI Codex wrote the new Lean proofs, adapted source material, checked the declarations and prepared the project files and metadata. Codex agents reviewed the component proofs. Each component was checked against upstream types in separate Lean imports before bundling. No human review is claimed.

See [formalization.yaml](formalization.yaml) for provenance and [LICENSE](LICENSE) for the Apache 2.0 terms. See also [third-party notices](Solution/NOTICE).

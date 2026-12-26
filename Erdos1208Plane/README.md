# A fixed exponent saving for distinct-distance subsets in the plane

For each n-point configuration in the plane, take the largest size of a subset in which different unordered pairs have different distances. Let F₂(n) be the minimum of this size over configurations. There exists a fixed δ > 0 such that F₂(n) = O(n^(1/2 − δ)). Consequently F₂(n) cannot eventually equal n^(1/2 − o(1)).

The exponent statement follows from the planar upper bound. The precise order of growth and the higher-dimensional cases remain outside the scope.

## Argument

The construction selects exactly n points in a Minkowski grid for every sufficiently large n. Each distance on the chosen subset accounts for at most two ordered pairs. Applying the sieve above its threshold and a direct estimate below it gives the required bound. The final step translates these estimates through the maximum and minimum in the definition of F₂. Solution/NOTICE details the adapted Lean sources.

## Statements

| Formal Conjectures | Lean declaration in this project |
| --- | --- |
| [`Erdos1208.erdos_1208.variants.upper_bound_plane_lpz`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/1208.lean#L158-L161) | `LPZPlane.erdos_1208.variants.upper_bound_plane_lpz` |
| [`Erdos1208.erdos_1208.variants.planar_exponent`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/1208.lean#L95-L98) | `LPZPlane.erdos_1208.variants.planar_exponent` |

## Sources and related formalizations

- Sungchul Lee, Cosmin Pohoata, Daniel G. Zhu, [The Minkowski grid has robustly many repeated distances](<https://arxiv.org/abs/2607.05374v1>). Corollary 3(3), planar case.

- [google-deepmind](<https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/1208.lean>) · Definitions and statements adapted from The Formal Conjectures Authors under Apache 2.0. The README links each target at the revision used for the type checks. The Lean headers record source revisions.
- [Drag0ndddd1118](<https://github.com/Drag0ndddd1118/jsp-001012-formalization/tree/2d0d10be8137304330039c548106545db0ddd2e4>) · Qin Zhao’s Lean work on problem 1207 provides grid construction, number field, lattice, parameter selection and sieve arguments.
- [n-yamaguchi-0729](<https://github.com/n-yamaguchi-0729/SawinTotallyRealTowers/tree/0301b51ee19870f9d9483bae163d847049eda631>) · Naganori Yamaguchi’s tower development is included via Qin Zhao’s project. The Apache 2.0 notices and adjustments are recorded in Solution/NOTICE.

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

See [formalization.yaml](formalization.yaml) for provenance and [LICENSE](LICENSE) for the Apache 2.0 terms. See also [third-party notices](Solution/NOTICE).

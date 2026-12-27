# Two bounds for single-vertex recolouring of degenerate graphs

In each of the following two cases, any two proper ℓ-colourings of an n-vertex d-degenerate graph can be joined through proper colourings by changing at most one vertex per step. When 2ℓ ≥ 3d + 3 the proof gives at most 21n² steps. With d + 2 colours it gives at most 20ᵈ n^(d+1) steps.

The second bound has degree d + 1. A quadratic bound with d + 2 colours for every d remains outside these results.

## Argument

The development uses list recolouring along degeneracy orderings. The first constant is uniform in the palette and degeneracy. In the second argument the constant may depend on d. Both versions allow unchanged steps and include the empty graph. The polynomial proof reuses arguments from the many-colours development.

## Statements

| Formal Conjectures | Lean declaration in this project |
| --- | --- |
| [`CerecedaConjecture.cereceda_conjecture.variants.many_colours`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/CerecedaConjecture.lean#L101-L105) | `CerecedaMany.cereceda_conjecture.variants.many_colours` |
| [`CerecedaConjecture.cereceda_conjecture.variants.polynomial`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/CerecedaConjecture.lean#L89-L93) | `CerecedaPolynomial.cereceda_conjecture.variants.polynomial` |

## Sources and related formalizations

- Nicolas Bousquet, Marc Heinrich, [A polynomial version of Cereceda's conjecture](<https://arxiv.org/abs/1903.05619>). Theorems 1 and 6.

- [google-deepmind](<https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/CerecedaConjecture.lean>) · Definitions and statements adapted from The Formal Conjectures Authors under Apache 2.0. The README links each target at the revision used for the type checks. The Lean headers record source revisions.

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

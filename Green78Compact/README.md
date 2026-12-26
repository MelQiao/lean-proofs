# Measure growth of small compact subsets of SO(3)

For every left-invariant probability measure μ on SO(3), a compact set A with 0 < μ(A) < 10⁻¹² satisfies μ(AA) > (2 + 10⁻¹²) μ(A). This supplies explicit witnesses for the compact-set growth assertion in Green's problem 78.

Only the compact-set bound for SO(3) is claimed. The stronger small-open-set estimate with growth factor 4 − ε is outside the scope.

## Argument

The proof uses a translation-overlap pseudometric, volume bounds on its balls, a decomposition into annuli and a rotation reversing direction. It specialises the dimension-bounded Lie group theorem to SO(3) and supplies a specific smallness threshold.

## Statements

| Formal Conjectures | Lean declaration in this project |
| --- | --- |
| [`Green78.green_78.variants.jing_tran`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/GreensOpenProblems/78.lean#L67-L71) | `Green78Compact.green_78.variants.jing_tran` |

## Sources and related formalizations

- Yifan Jing, Chieu-Minh Tran, [Minimal and nearly minimal measure expansions in connected unimodular groups](<https://arxiv.org/abs/2006.01824>). Theorem 1.3, SO(3) case.

- [google-deepmind](<https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/GreensOpenProblems/78.lean>) · Definitions and statements adapted from The Formal Conjectures Authors under Apache 2.0. The README links each target at the revision used for the type checks. The Lean headers record source revisions.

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

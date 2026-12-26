# The logarithmic cutoff for almost affine invariance over prime fields

For a positive integer cutoff K(p), consider all affine maps x ↦ ax + b modulo a prime p with integer coefficients of absolute value at most K(p) and p not dividing a. If K(p) = o(log p), one can choose sets of density tending to 1/2 whose maximum symmetric difference with their images is o(p). Conversely, for any c > 0, some ε > 0 works for all sufficiently large primes. At cutoffs at least c log p, every set within ε of half density has maximum error greater than εp.

The two selected propositions give the construction and the uniform obstruction. Both limits in the construction refer to the same family of sets along the primes.

## Argument

The construction uses deterministic greedy unions in place of random majority voting. The obstruction tracks changes of Fourier mass under multiplication by small primes using truncated valuations. The two proofs retain separate namespaces with definitionally equal error functions.

## Statements

| Formal Conjectures | Lean declaration in this project |
| --- | --- |
| [`Green90.green_90.variants.obstruction`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/GreensOpenProblems/90.lean#L100-L104) | `Green90Obstruction.green_90.variants.obstruction` |
| [`Green90.green_90.variants.construction`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/GreensOpenProblems/90.lean#L91-L94) | `Green90Construction.green_90.variants.construction` |

## Sources and related formalizations

- Jie Ma, Quanyu Tang, Max Wenqiang Xu, [Almost Affine Invariance Over Prime Fields: Green Problem 90](<https://arxiv.org/abs/2605.13454>). Propositions 2.1 and 3.1.

- [google-deepmind](<https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/GreensOpenProblems/90.lean>) · Definitions and statements adapted from The Formal Conjectures Authors under Apache 2.0. The README links each target at the revision used for the type checks. The Lean headers record source revisions.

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

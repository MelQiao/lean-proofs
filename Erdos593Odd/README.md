# Graphs of chromatic number aleph one excluding an odd cycle homomorphism

For every odd k ≥ 3 there exists a graph of chromatic number exactly ℵ₁ admitting no homomorphism from the cycle of length k. The prohibition includes maps that identify vertices.

This is the graph analogue in Erdős problem 593. The main classification concerns 3-uniform hypergraphs. The statement places no extra restriction on the order of the graph.

## Argument

Use a shift graph on increasing sequences and a product with a complete graph to control the chromatic number. Tracking the position of a shared element rules out the relevant odd closed walks, even when the vertices of a walk repeat. The proof retains the universe parameter in the upstream declaration.

## Statements

| Formal Conjectures | Lean declaration in this project |
| --- | --- |
| [`Erdos593.erdos_593.variants.graph_case_no_odd_cycle`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/593.lean#L178-L184) | `Erdos593Odd.erdos_593.variants.graph_case_no_odd_cycle` |

## Sources and related formalizations

- Paul Erdős, Fred Galvin, András Hajnal, [On set-systems having large chromatic number and not containing prescribed subsystems](<https://users.renyi.hu/~p_erdos/1975-24.pdf#page=4>). Theorem C, attributed there to Erdős and Hajnal.

- [google-deepmind](<https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/593.lean>) · Definitions and statements adapted from The Formal Conjectures Authors under Apache 2.0. The README links each target at the revision used for the type checks. The Lean headers record source revisions.
- [lefttosolve2](<https://github.com/lefttosolve2/open-math-agents/blob/437ddc26a28c63961a93c691a8fb7d20392bf975/proofs/Erdos593.erdos_593.lean#L4925>) · The shift graph argument there states an injectivity hypothesis. Its core argument also applies to more general maps.
- [SamPetkov](<https://github.com/SamPetkov/Erdos593-formalization/blob/main/Erdos593/Graph/ShiftGraphHost.lean>) · Related shift graph work excludes short odd closed walks and bounds the chromatic number from below.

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

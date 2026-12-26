# The exact number of colours for rainbow five-cycles

For all sufficiently large n, among simple graphs on n vertices with exactly ⌊n²/4⌋ + 1 edges, the least number of edge colours making every copy of the five-cycle rainbow is ⌊n/2⌋ + 3. Both the graph and colouring are chosen in the minimisation.

This concerns five-cycles only. It does not assert a threshold for small n or an asymptotic formula for longer odd cycles.

## Argument

For the upper bound add an edge on the larger side of a balanced complete bipartite graph. For the converse, a neighbourhood estimate and a maximum cut leave very few exceptional edges. Counting forced colours across the cut gives the lower bound, and the construction ensures that the infimum ranges over a nonempty set. The proof is a reconstruction of the known result attributed to Erdős and Simonovits.

## Statements

| Formal Conjectures | Lean declaration in this project |
| --- | --- |
| [`Erdos809.erdos_809.variants.five_cycle`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/809.lean#L107-L109) | `Erdos809Five.erdos_809.variants.five_cycle` |

## Sources and related formalizations

- [Erdős problem 809](<https://www.erdosproblems.com/809>). Five-cycle case.
- Matija Bucić, Kaizhe Chen, Jie Ma, [On a maximal anti-Ramsey conjecture of Burr, Erdős, Graham, and Sós](<https://arxiv.org/abs/2603.18952>). Page 2, five-cycle formula.
- S. A. Burr, P. Erdős, R. L. Graham, V. T. Sós, [Maximal Antiramsey Graphs and the Strong Chromatic Number](<https://users.renyi.hu/~p_erdos/1989-10.pdf#page=6>). Theorem 4.1 and the preceding discussion.

- [google-deepmind](<https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/809.lean>) · Definitions and statements adapted from The Formal Conjectures Authors under Apache 2.0. The README links each target at the revision used for the type checks. The Lean headers record source revisions.
- [Palomar entry](<https://palomar-registry.org/entry.html?id=PALOMAR-2026-09-30-000004&version=1>) · This related result concerns cycles of length at least seven.
- [Palomar entry](<https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-09-000006&version=1>) · This related result concerns cycles of length at least seven.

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

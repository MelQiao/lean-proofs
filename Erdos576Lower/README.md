# A lower bound for the Turán number of the cube graph

For every ε > 0 and all sufficiently large n, the maximum number of edges of a simple graph on n vertices containing no cube Q₃ as a subgraph is at least (1/2 − ε)n^(3/2).

Subgraphs need not be induced. This lower bound leaves the exact growth rate open.

## Argument

On pairs over a prime field join distinct (x,y) and (u,v) when y + v = xu. Every vertex has at least p − 1 neighbours and distinct vertices share at most one neighbour. The graph therefore avoids a square face of the cube. Choose a prime just below or equal to √n and pad with isolated vertices. This gives the bound for all sufficiently large orders.

## Statements

| Formal Conjectures | Lean declaration in this project |
| --- | --- |
| [`Erdos576.erdos_576.variants.lower_bound`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/576.lean#L74-L78) | `Erdos576Lower.erdos_576.variants.lower_bound` |

## Sources and related formalizations

- [Erdős problem 576](<https://www.erdosproblems.com/576>). Cube lower bound.
- Paul Erdős, Miklós Simonovits, [Some extremal problems in graph theory](<https://www.renyi.hu/~p_erdos/1970-22.pdf#page=2>). Page 378, equation (2) on four-cycles.

- [google-deepmind](<https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/576.lean>) · Definitions and statements adapted from The Formal Conjectures Authors under Apache 2.0. The README links each target at the revision used for the type checks. The Lean headers record source revisions.
- [plby](<https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos765.lean#L24>) · The four-cycle asymptotic by Aristotle and Jeremy Tan Jie Rui also implies this lower bound by containment. Here the construction proves the cube statement directly.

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

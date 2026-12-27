# Forbidden graph configurations and zero-sum subsequences

These three results describe how large a graph or sequence can be while avoiding a specified pattern. The first two constructions avoid odd closed walks of a prescribed length and cube subgraphs, respectively. The third result gives the exact length at which a zero-sum subsequence becomes unavoidable.

## Graphs of chromatic number aleph one excluding an odd cycle homomorphism

For every odd k ≥ 3 there exists a graph of chromatic number exactly ℵ₁ admitting no homomorphism from the cycle of length k. The prohibition includes maps that identify vertices.

This is the graph analogue in Erdős problem 593. The main classification concerns 3-uniform hypergraphs. The statement places no extra restriction on the order of the graph.

### Argument

Use a shift graph on increasing sequences and a product with a complete graph to control the chromatic number. Tracking the position of a shared element rules out the relevant odd closed walks, even when the vertices of a walk repeat. The proof retains the universe parameter in the upstream declaration.

### Statements

| Formal Conjectures | Lean declaration in this project |
| --- | --- |
| [`Erdos593.erdos_593.variants.graph_case_no_odd_cycle`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/593.lean#L178-L184) | `Erdos593Odd.erdos_593.variants.graph_case_no_odd_cycle` |

### Sources and related formalizations

- Paul Erdős, Fred Galvin, András Hajnal, [On set-systems having large chromatic number and not containing prescribed subsystems](<https://users.renyi.hu/~p_erdos/1975-24.pdf#page=4>). Theorem C, attributed there to Erdős and Hajnal.

- [google-deepmind](<https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/593.lean>) · Definitions and statements adapted from The Formal Conjectures Authors under Apache 2.0. The README links each target at the revision used for the type checks. The Lean headers record source revisions.
- [lefttosolve2](<https://github.com/lefttosolve2/open-math-agents/blob/437ddc26a28c63961a93c691a8fb7d20392bf975/proofs/Erdos593.erdos_593.lean#L4925>) · The shift graph argument there states an injectivity hypothesis. Its core argument also applies to more general maps.
- [SamPetkov](<https://github.com/SamPetkov/Erdos593-formalization/blob/main/Erdos593/Graph/ShiftGraphHost.lean>) · Related shift graph work excludes short odd closed walks and bounds the chromatic number from below.

## A lower bound for the Turán number of the cube graph

For every ε > 0 and all sufficiently large n, the maximum number of edges of a simple graph on n vertices containing no cube Q₃ as a subgraph is at least (1/2 − ε)n^(3/2).

Subgraphs need not be induced. This lower bound leaves the exact growth rate open.

### Argument

On pairs over a prime field join distinct (x,y) and (u,v) when y + v = xu. Every vertex has at least p − 1 neighbours and distinct vertices share at most one neighbour. The graph therefore avoids a square face of the cube. Choose a prime just below or equal to √n and pad with isolated vertices. This gives the bound for all sufficiently large orders.

### Statements

| Formal Conjectures | Lean declaration in this project |
| --- | --- |
| [`Erdos576.erdos_576.variants.lower_bound`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/576.lean#L74-L78) | `Erdos576Lower.erdos_576.variants.lower_bound` |

### Sources and related formalizations

- [Erdős problem 576](<https://www.erdosproblems.com/576>). Cube lower bound.
- Paul Erdős, Miklós Simonovits, [Some extremal problems in graph theory](<https://www.renyi.hu/~p_erdos/1970-22.pdf#page=2>). Page 378, equation (2) on four-cycles.

- [google-deepmind](<https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/576.lean>) · Definitions and statements adapted from The Formal Conjectures Authors under Apache 2.0. The README links each target at the revision used for the type checks. The Lean headers record source revisions.
- [plby](<https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos765.lean#L24>) · The four-cycle asymptotic by Aristotle and Jeremy Tan Jie Rui also implies this lower bound by containment. Here the construction proves the cube statement directly.

## The Davenport constant of a product of two cyclic groups

For positive integers m and n with m dividing n, the Davenport constant of Cₘ × Cₙ equals m + n − 1. This is the least length forcing a nonempty zero-sum subsequence in every sequence of at least that length. Repetitions are allowed.

The equality includes m = 1 and the trivial group. The rank-three problem remains outside the scope.

### Argument

Chevalley–Warning produces zero-sum blocks modulo a prime. Strong induction on the first modulus gives the upper bound and a witness for the defining infimum. Repeating the two coordinate generators m − 1 and n − 1 times gives the lower bound. The proof converts selected indices to sublists while retaining repeated values.

### Statements

| Formal Conjectures | Lean declaration in this project |
| --- | --- |
| [`DavenportConstantRankThree.davenport_constant_rank_three.variants.rank_two`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/DavenportConstantRankThree.lean#L103-L106) | `DavenportRankTwo.davenport_constant_rank_three.variants.rank_two` |

### Sources and related formalizations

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

MelQiao directed the project. OpenAI Codex wrote the new Lean proofs, adapted source material, checked the declarations and prepared the project files and metadata. Codex agents reviewed the component proofs. The individual projects were checked against the upstream types in separate Lean imports before bundling. No human review is claimed.

See [formalization.yaml](formalization.yaml) for provenance and [LICENSE](LICENSE) for the Apache 2.0 terms.

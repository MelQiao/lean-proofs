# Measure doubling of small open sets in SO(3)

For each left-invariant probability measure μ on SO(3) and each ε > 0,
one positive threshold δ works for every open A with μ(A) < δ.
The set of all products of two elements of A has measure at least
(4 − ε)μ(A). The empty set gives equality. Theorem 1.1 of Jing, Tran and Zhang
prints a strict inequality. For positive measure, applying the Lean
theorem at ε/2 gives the strict inequality at ε.

[Green's problem 78](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/GreensOpenProblems/78.lean#L53)
uses the Borel structure on the group of real 3 × 3 special orthogonal
matrices. The name in both [Challenge](Challenge.lean) and
[LocalGrowth](LocalGrowth.lean#L178) is `Green78Cover.green_78`.
Challenge imports only Mathlib. It contains a deliberate hole.
LocalGrowth builds independently and supplies the proof.

The theorem is due to [Jing, Tran and Zhang](https://arxiv.org/abs/2304.09619).
We specialize [Machado's method](https://arxiv.org/abs/2401.14062v5).
[Concentration](Concentration.lean) covers small approximate subgroups
using translates of neighborhoods of rotation subgroups.
[Transport](Transport.lean) uses Tau Ceti to pair points in local
coordinates. [LocalGrowth](LocalGrowth.lean) proves the required local
estimate and applies the geometric reduction. The final theorem has no
unproved model or concentration hypothesis.

The files named Solution and Solution/* are shared with the
[compact-set project](https://github.com/MelQiao/lean-proofs/tree/ea0ab1ec82973075f0a8ec7293263f004931c799/Green78Compact).
Its bound uses a fixed factor just above two. The claim here concerns
all positive ε and open sets. It leaves the strong conjecture open.

## Local checks

Run these commands in this directory. The warning about the hole in
Challenge is expected. Import the two modules in separate Lean processes.

```sh
lake exe cache get
lake build Challenge
lake --wfail build LocalGrowth
printf 'import LocalGrowth\n#check Green78Cover.green_78\n#print axioms Green78Cover.green_78\n' | lake env lean --stdin
```

The solution uses only `propext`, `Classical.choice` and `Quot.sound`.
[Comparator](comparator.json) selects LocalGrowth as the solution module.
See [formalization.yaml](formalization.yaml) for sources and AI assistance.

# The averaging bound in Erdős problem 27

For each modulus in an interval of positive integers, choose one residue
class. The uncovered set has natural density at most the product of
the factors (1 − 1/m) over the moduli. This is the averaging observation in
[Erdős 27](https://www.erdosproblems.com/27), also discussed by
[Filaseta, Ford, Konyagin, Pomerance and Yu, p. 4](https://arxiv.org/pdf/math/0507374#page=4).

The proof chooses each residue class on a common period to cover at least
a 1/m fraction of the points still uncovered. Periodicity then gives the
natural density. The argument includes the empty interval and modulus one.
It does not address the main question about a uniform multiplicative interval.

The definitions and statement are adapted from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/27.lean#L72-L80)
under Apache 2.0. OpenAI Codex agents wrote the Lean proof and checked
its statement and axiom dependencies. Run `lake exe cache get` and
`lake --wfail build Solution`. The separate Challenge file leaves the
target open by design.

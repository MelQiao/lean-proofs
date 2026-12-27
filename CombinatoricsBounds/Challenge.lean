/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.BigOperators.Group.List.Defs

/-!
# Erdős 593, the odd-cycle graph variant

The statement and definition of the chromatic cardinal are adapted from
google-deepmind/formal-conjectures at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63,
FormalConjectures/ErdosProblems/593.lean and
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean.

The graph result is attributed there to Erdős, Galvin and Hajnal (1975).
-/

@[expose] public section

open Cardinal SimpleGraph

namespace Erdos593Odd

universe u

/-- The infimum of the cardinalities of all palettes admitting a proper coloring. -/
noncomputable def chromaticCardinal {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : #C = κ), Nonempty (G.Coloring C)}

/-- For any odd `k ≥ 3` some graph of chromatic cardinal precisely ℵ₁ admits
no homomorphism from the cycle of length `k`. -/
theorem erdos_593.variants.graph_case_no_odd_cycle :
    ∀ k : ℕ, Odd k → 3 ≤ k →
      ∃ (V : Type u) (G : SimpleGraph V),
        chromaticCardinal G = ℵ_ 1 ∧
        IsEmpty (cycleGraph k →g G) := by
  sorry

end Erdos593Odd

end

/-!
# The lower bound in Erdős problem 576

Adapted from google-deepmind/formal-conjectures at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63.
The graph and statement come from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean`
and `FormalConjectures/ErdosProblems/576.lean`, respectively.

* [Erdős problem 576](https://www.erdosproblems.com/576)
* [ErSi70] Erdős, P. and Simonovits, M., *Some extremal problems in graph theory*.
  Combinatorial theory and its applications, I-III (1970), 377-390.
-/

@[expose] public section

namespace Erdos576Lower

open Filter SimpleGraph
open scoped Finset

/-- `hypercube n` is the `n`-dimensional hypercube graph `Qₙ`: the vertices are the `n`-bit
vectors, and two vertices are adjacent when they differ in exactly one coordinate. -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := #{i | u i ≠ v i} = 1
  symm.symm _ _ h := by
    refine Eq.trans ?_ h
    exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ ne_comm)
  loopless.irrefl _ := by simp

/--
Erdős and Simonovits [ErSi70] proved that
$(1/2+o(1))n^{3/2}\leq\mathrm{ex}(n;Q_3)$.
-/
theorem erdos_576.variants.lower_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 / 2 - ε) * (n : ℝ) ^ (3 / 2 : ℝ) ≤
        (extremalNumber n (hypercube 3) : ℝ) := by
  sorry

end Erdos576Lower

end

/-!
# The Davenport constant of a product of two cyclic groups

Definitions and statement adapted from google-deepmind/formal-conjectures,
`FormalConjectures/Paper/DavenportConstantRankThree.lean`, revision
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`.

J. E. Olson, *A combinatorial problem on finite Abelian groups, II*,
J. Number Theory 1 (1969), 195–199.
[doi:10.1016/0022-314X(69)90037-7](https://doi.org/10.1016/0022-314X(69)90037-7)
-/

@[expose] public section

namespace DavenportRankTwo

/-- A sequence `s : List G` contains a nonempty zero-sum subsequence. -/
def HasNonemptyZeroSumSublist {G : Type*} [AddCommGroup G] (s : List G) : Prop :=
  ∃ t : List G, t.Sublist s ∧ t ≠ [] ∧ t.sum = 0

/-- The Davenport constant $\mathsf{D}(G)$ of an additive abelian group $G$: the least natural
number $d$ such that every list over $G$ of length at least $d$ has a nonempty zero-sum sublist. -/
noncomputable def davenportConstant (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {d : ℕ | ∀ s : List G, d ≤ s.length → HasNonemptyZeroSumSublist s}

/--
**Olson's theorem for rank-two finite abelian groups** (Olson 1969).

For all positive integers $n_1, n_2 \ge 1$ with $n_1 \mid n_2$,
$$
  \mathsf{D}(\mathbb{Z}/n_1\mathbb{Z} \times \mathbb{Z}/n_2\mathbb{Z}) = n_1 + n_2 - 1.
$$
-/
theorem davenport_constant_rank_three.variants.rank_two (n₁ n₂ : ℕ)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (h12 : n₁ ∣ n₂) :
    davenportConstant (ZMod n₁ × ZMod n₂) = n₁ + n₂ - 1 := by
  sorry

end DavenportRankTwo

end

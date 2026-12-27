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

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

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

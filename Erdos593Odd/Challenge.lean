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

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.SetTheory.Cardinal.Aleph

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

/-
Copyright 2025, 2026 The Formal Conjectures Authors.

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

/-
Adapted definitions and target from google-deepmind/formal-conjectures
d3dbc6f0a6e87ee69238d653b045db30ca5a6c63, FormalConjecturesForMathlib/Geometry/Metric.lean
and FormalConjectures/ErdosProblems/1208.lean. Standalone namespace and imports.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Lattice.Nat

/-!
# Erdős 1208, planar upper bound

Lee, Pohoata and Zhu, *The Minkowski grid has robustly many repeated distances*,
[arXiv:2607.05374v1](https://arxiv.org/abs/2607.05374v1), Corollary 3(3).
-/

@[expose] public section

open Filter
open scoped Asymptotics

namespace LPZPlane

variable {X : Type*} [MetricSpace X] in
/-- A set `A` in a metric space has *pairwise distinct distances* if any two pairs of distinct
points of `A` realising the same distance are equal as unordered pairs: whenever
`x, y, z, w ∈ A` with `x ≠ y`, `z ≠ w` and `dist x y = dist z w`, then `{x, y} = {z, w}`. -/
def PairwiseDistinctDistances (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
    x ≠ y → z ≠ w → dist x y = dist z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z)

/-- A finite set has distinct distances if equal distances between pairs of distinct points
determine the same unordered pair. -/
def HasDistinctDistances {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  PairwiseDistinctDistances (S : Set (EuclideanSpace ℝ (Fin d)))

/-- Largest cardinality of a distinct-distance subset of $P$. -/
noncomputable def maxDistinctDistanceSubset {d : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin d))) : ℕ :=
  sSup {m | ∃ S ⊆ P, HasDistinctDistances S ∧ S.card = m}

/-- Minimum, over all $n$-point sets in $\mathbb{R}^d$, of the largest cardinality of a
distinct-distance subset. -/
noncomputable def F (d n : ℕ) : ℕ :=
  sInf {m | ∃ P : Finset (EuclideanSpace ℝ (Fin d)), P.card = n ∧ maxDistinctDistanceSubset P = m}

/-- A fixed saving in the exponent of the planar upper bound. -/
theorem erdos_1208.variants.upper_bound_plane_lpz :
    ∃ δ : ℝ, 0 < δ ∧
      (fun n => (F 2 n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ ((1 : ℝ) / 2 - δ) := by
  sorry

/-- The fixed saving rules out an exponent tending to one half. -/
theorem erdos_1208.variants.planar_exponent :
    ¬ ∃ o : ℕ → ℝ, o =o[atTop] (fun _ => (1 : ℝ)) ∧
      (fun n => (F 2 n : ℝ)) =ᶠ[atTop] fun n => (n : ℝ) ^ ((1 : ℝ) / 2 - o n) := by
  sorry

end LPZPlane

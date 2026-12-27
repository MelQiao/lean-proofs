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

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Green problem 78, open sets

Adapted from FormalConjectures/GreensOpenProblems/78.lean at
d3dbc6f0a6e87ee69238d653b045db30ca5a6c63. Only the main declaration is included.
See Jing, Tran and Zhang, [Theorems 1.1 and 10.4](https://arxiv.org/pdf/2304.09619).
-/

@[expose] public section

open MeasureTheory Pointwise

namespace Green78Compact

/-- The rotation group $SO(3)$, as the group of real $3 \times 3$ orthogonal matrices of
determinant $1$, with the subspace topology from the matrices. -/
abbrev SO3 := ↥(Matrix.specialOrthogonalGroup (Fin 3) ℝ)

end Green78Compact

open Green78Compact

namespace Green78Cover

theorem green_78 (μ : Measure SO3)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set SO3, IsOpen A → μ.real A < δ →
      (4 - ε) * μ.real A ≤ μ.real (A * A) := by
  sorry

end Green78Cover

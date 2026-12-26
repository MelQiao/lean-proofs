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

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Compact-set measure doubling in SO(3)

Adapted from Formal Conjectures, `FormalConjectures/GreensOpenProblems/78.lean` at
`685248b9d6c7d694d8f07fa39723ebd7d4c32768`.
The source is Jing and Tran, [Theorem 1.3](https://arxiv.org/abs/2006.01824).
-/

@[expose] public section

open MeasureTheory Pointwise
namespace Green78Compact

abbrev SO3 := ↥(Matrix.specialOrthogonalGroup (Fin 3) ℝ)

theorem green_78.variants.jing_tran (μ : Measure SO3)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    ∃ η : ℝ, 10 ^ (-12 : ℤ) ≤ η ∧ ∃ C : ℝ, 0 < C ∧ ∀ A : Set SO3, IsCompact A →
      0 < μ.real A → μ.real A < C → (2 + η) * μ.real A < μ.real (A * A) := by
  sorry

end Green78Compact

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

public import Solution.Rotation
public import Solution.Sweep
public import Mathlib.Tactic.NormNum

/-!
# Measure doubling for compact sets in SO(3)

The statement and rotation group are adapted from Formal Conjectures,
`FormalConjectures/GreensOpenProblems/78.lean` at
`685248b9d6c7d694d8f07fa39723ebd7d4c32768`.

The result is the SO(3) case of Jing and Tran, *Minimal and nearly minimal
measure expansions in connected unimodular groups*, [Theorem 1.3](https://arxiv.org/abs/2006.01824).
We use the translated-overlap pseudometric from their Proposition 7.1.
The argument here uses an integral estimate on its balls and the geometry
of rotation axes to rule out a small doubling constant.
-/

@[expose] public section

open MeasureTheory Pointwise
namespace Green78Compact

attribute [local instance] soTopologicalGroup soSecondCountable
  Rotation.soCompact Rotation.soConnected

open Rotation

noncomputable def rotationSweep : Length.Sweep SO3 where
  p g u := g * Z u * g⁻¹
  cont := (continuous_fst.mul (Z_cont.comp continuous_snd)).mul continuous_fst.inv
  zero := by intro g; simp [Z_zero]
  sub := by
    intro g a b
    have he : (Z a)⁻¹ * Z b = Z (b - a) := by
      rw [inv_mul_eq_iff_eq_mul, ← Z_add, add_sub_cancel]
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (Z a)⁻¹, he]
  period := 2 * Real.pi
  reduce := by
    intro g s
    obtain ⟨v,hv,he,_⟩ := Rotation.period s
    exact ⟨v,hv,by rw [he]⟩
  reverse := ⟨Y Real.pi, fun s => by simp [Rotation.reverse]⟩
  generate := by
    intro x
    obtain ⟨a,b,c,he⟩ := euler x
    exact ⟨1,P,1,a,b,c,by simpa [conjugate] using he⟩

theorem green_78.variants.jing_tran (μ : Measure SO3)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    ∃ η : ℝ, 10 ^ (-12 : ℤ) ≤ η ∧ ∃ C : ℝ, 0 < C ∧ ∀ A : Set SO3, IsCompact A →
      0 < μ.real A → μ.real A < C → (2 + η) * μ.real A < μ.real (A * A) := by
  refine ⟨1 / 10 ^ 12, by norm_num, 1 / 10 ^ 12, by norm_num, ?_⟩
  intro A hA ha hs
  by_contra! hd
  let d : Length SO3 := ⟨loss μ A, loss_one μ A, loss_inv μ A, loss_mul_le μ hA⟩
  have hp : d.Profile μ (μ.real A / 10) := by
    refine ⟨by linarith, by linarith, continuous_loss μ hA, ?_, ?_⟩
    · intro r hr
      apply le_trans _ (ball_lower μ hA ha hs hd (show r ≤ μ.real A by linarith))
      linarith
    · intro r h0 hr
      apply le_trans (ball_upper μ hA ha hs hd h0 (by linarith)) _
      linarith
  exact hp.impossible rotationSweep

end Green78Compact

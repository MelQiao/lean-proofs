/-
Copyright 2026 The Formal Conjectures Authors.

Adapted from Open Quantum Problem 14 for standalone verification.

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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# An upper bound on the dimension of quantum error-correcting codes

For any admissible positive error dimension e, we exhibit an e-dimensional
space of errors on the complex n-dimensional Hilbert space. Every code
correcting all those errors has dimension at most the ceiling of n / e.
This bounds what one can guarantee knowing only the error dimension.

The proof uses coordinate blocks of size at most that ceiling. We extend
the span of the block projections to dimension e if necessary. On each
nonzero correcting code some block projection acts nontrivially, so the
Knill–Laflamme condition forces it to be injective on the code.
-/

@[expose] public section
noncomputable section
namespace OpenQuantumProblem14

/-- The $n$-dimensional Hilbert space $\mathbb{C}^n$. -/
abbrev Hilb (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Operators on $\mathbb{C}^n$. -/
abbrev Op (n : ℕ) := Hilb n →L[ℂ] Hilb n

/-- The code `C` corrects the error model `E` (the Knill–Laflamme condition): for all
$A, B \in E$ there is a scalar $s$ with $P_C A^* B P_C = s P_C$. -/
def CorrectsErrors {n : ℕ} (C : Submodule ℂ (Hilb n)) (E : Submodule ℂ (Op n)) : Prop :=
  ∀ A ∈ E, ∀ B ∈ E, ∃ s : ℂ,
    C.starProjection * (star A * B) * C.starProjection = s • C.starProjection

/-- The upper bound from the background to IQOQI Open Quantum Problem 14. -/
theorem tough_error_models.variants.upper_bound (e n : ℕ) (he : 1 ≤ e) (hen : e ≤ n ^ 2) :
    ∃ E : Submodule ℂ (Op n), Module.finrank ℂ E = e ∧
      ∀ C : Submodule ℂ (Hilb n), CorrectsErrors C E →
        Module.finrank ℂ C ≤ ⌈(n : ℝ) / e⌉₊ := by
  let k := ⌈(n : ℝ) / e⌉₊
  -- Put the coordinate vectors into e blocks of size at most k, padding with zeros.
  obtain ⟨f⟩ : Nonempty (Fin n ↪ Fin k × Fin e) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact_mod_cast (div_le_iff₀ (by positivity : (0 : ℝ) < e)).mp (Nat.le_ceil ((n : ℝ) / e)))
  let v := Function.extend f (fun j => EuclideanSpace.single j (1 : ℂ)) 0
  let V (i : Fin e) := Submodule.span ℂ (Set.range fun a : Fin k => v (a, i))
  let P (i : Fin e) := (V i).starProjection
  let S := Submodule.span ℂ (Set.range P)
  -- Extend the span of the projections to dimension e, even if some blocks are empty.
  have extend (d : ℕ) (hd : Module.finrank ℂ S ≤ d) (hd' : d ≤ n ^ 2) :
      ∃ E : Submodule ℂ (Op n), S ≤ E ∧ Module.finrank ℂ E = d := by
    induction d, hd using Nat.le_induction with
    | base => exact ⟨S, le_rfl, rfl⟩
    | succ d _ ih =>
      obtain ⟨E, hSE, hE⟩ := ih (by omega)
      have dim : Module.finrank ℂ (Op n) = n ^ 2 := by
        rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Hilb n) (F' := Hilb n)).finrank_eq,
          Module.finrank_linearMap, finrank_euclideanSpace_fin, sq]
      obtain ⟨T, hT⟩ := E.exists_of_finrank_lt (by rw [hE, dim]; omega)
      have ht : T ∉ E := by simpa using hT 1 one_ne_zero
      exact ⟨_, hSE.trans le_sup_left, by rw [Submodule.finrank_sup_span_singleton ht, hE]⟩
  obtain ⟨E, hSE, hE⟩ := extend e (by simpa using! finrank_range_le_card (R := ℂ) P) hen
  refine ⟨E, hE, fun C hC => ?_⟩
  rcases eq_or_ne C ⊥ with rfl | h
  · simp
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by contrapose! hx0; ext j; exact hx0 j
  let i := (f j).2
  have hp : P i ∈ E := hSE (Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨c, hc⟩ := hC _ hp _ hp
  have hc0 : c ≠ 0 := by
    rintro rfl
    have hz : P i * C.starProjection = 0 := by
      apply star_mul_self_eq_zero.mp
      simpa [star_mul, (isSelfAdjoint_starProjection C).star_eq, mul_assoc] using hc
    have hpx := DFunLike.congr_fun hz x
    rw [mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.mpr hx] at hpx
    have ho := ((V i).starProjection_apply_eq_zero_iff.mp hpx) _
      (Submodule.subset_span (Set.mem_range_self (f j).1))
    simp [v, i, f.injective.extend_apply, EuclideanSpace.inner_single_left, hj] at ho
  -- Knill–Laflamme makes this nonzero block projection injective on the code.
  refine le_trans (LinearMap.finrank_le_finrank_of_injective
    (f := (V i).orthogonalProjectionOnto.toLinearMap.domRestrict C) ?_) ?_
  · intro y z hyz
    have hyz' : P i y = P i z := congrArg Subtype.val hyz
    have hv (u : C) : C.starProjection (star (P i) (P i u)) = c • (u : Hilb n) := by
      simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun hc (u : Hilb n)
    exact Subtype.ext (smul_right_injective _ hc0 (by dsimp; rw [← hv, ← hv, hyz']))
  · simpa using! finrank_range_le_card (R := ℂ) (fun a : Fin k => v (a, i))

end OpenQuantumProblem14

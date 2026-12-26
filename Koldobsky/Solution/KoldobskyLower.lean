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

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Linear lower bound for Koldobsky's discrete slicing problem

Adapted from `FormalConjectures/Paper/KoldobskyDiscreteSlicing.lean` in
google-deepmind/formal-conjectures at 685248b9d6c7d694d8f07fa39723ebd7d4c32768.
This standalone version retains the two definitions and the lower bound in a new
namespace, omitting the other statements and repository-specific attributes.

Source: M. Alexander, M. Henk and A. Zvavitch, *A discrete version of Koldobsky's
slicing inequality*, [arXiv:1511.02702](https://arxiv.org/abs/1511.02702).
-/

@[expose] public section

open MeasureTheory

namespace KoldobskyLower

/-- The standard integer lattice $\mathbb{Z}^n \subset \mathbb{R}^n$. -/
def intLattice (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Set.range fun z : Fin n → ℤ => WithLp.toLp 2 fun i => (z i : ℝ)

/-- The central hyperplane $y^\perp = \{x \in \mathbb{R}^n : \langle x, y \rangle = 0\}$
orthogonal to $y$. -/
def centralHyperplane {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | inner ℝ x y = 0}

/-- The unit cross-polytope. -/
private def cross (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∑ i, |x i| ≤ 1}

variable {n : ℕ}

private lemma coord_bound {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ cross n) (i : Fin n) :
    |x i| ≤ 1 :=
  (Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)).trans hx

private lemma cross_convex (n : ℕ) : Convex ℝ (cross n) := by
  intro x hx y hy a b ha hb hab
  change ∑ i, |a * x i + b * y i| ≤ 1
  calc
    _ ≤ ∑ i, (a * |x i| + b * |y i|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x i) (b * y i)
    _ = a * (∑ i, |x i|) + b * (∑ i, |y i|) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by simpa using hab

private lemma cross_closed (n : ℕ) : IsClosed (cross n) := by
  exact isClosed_le (by fun_prop) continuous_const

private lemma cross_compact (n : ℕ) : IsCompact (cross n) := by
  have h : IsCompact (Set.Icc (fun _ : Fin n => (-1 : ℝ)) (fun _ => 1)) := isCompact_Icc
  refine (h.image (PiLp.continuous_toLp 2 _)).of_isClosed_subset (cross_closed n) ?_
  intro x hx
  exact ⟨x.ofLp, ⟨fun i => (abs_le.mp (coord_bound hx i)).1,
    fun i => (abs_le.mp (coord_bound hx i)).2⟩, rfl⟩

private lemma cross_finite (n : ℕ) : (cross n ∩ intLattice n).Finite := by
  have h : {z : Fin n → ℤ | ∀ i, z i ∈ Set.Icc (-1) 1}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine (h.image fun z => WithLp.toLp 2 fun i => (z i : ℝ)).subset ?_
  rintro _ ⟨hx, z, rfl⟩
  refine ⟨z, fun i => ?_, rfl⟩
  have hi : |(z i : ℝ)| ≤ 1 := coord_bound hx i
  exact_mod_cast abs_le.mp hi

private lemma cross_span (n : ℕ) : Submodule.span ℝ (cross n ∩ intLattice n) = ⊤ := by
  apply top_unique
  rw [← (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq, OrthonormalBasis.coe_toBasis]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  rw [EuclideanSpace.basisFun_apply]
  constructor
  · simp [cross, EuclideanSpace.single, PiLp.single_apply, apply_ite abs]
  · refine ⟨Pi.single i 1, ?_⟩
    ext j
    simp [EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]

private lemma cross_volume (n : ℕ) [Nonempty (Fin n)] :
    volume.real (cross n) = 2 ^ n / (n.factorial : ℝ) := by
  have h : volume (cross n) = ENNReal.ofReal (2 ^ n / (n.factorial : ℝ)) := by
    rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
      (cross_closed n).measurableSet.nullMeasurableSet]
    simpa [Set.preimage, cross, Real.Gamma_nat_eq_factorial, Real.Gamma_add_one,
      Real.Gamma_one] using volume_sum_rpow_le (Fin n) (le_refl (1 : ℝ)) 1
  rw [measureReal_def, h, ENNReal.toReal_ofReal (by positivity)]

-- The nth term of the series for exp(n) gives n^n / n! ≤ e^n.
private lemma cross_volume_bound (hn : 2 ≤ n) :
    (n : ℝ) * (volume.real (cross n)) ^ ((1 : ℝ) / n) ≤ 2 * Real.exp 1 := by
  have hn' : n ≠ 0 := by omega
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  apply le_of_pow_le_pow_left₀ hn' (by positivity)
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow measureReal_nonneg hn', cross_volume,
    mul_pow, ← Real.exp_nat_mul, mul_one]
  calc
    _ = 2 ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp n (by positivity) n)
      (by positivity)

/-- **Linear lower bound (Alexander–Henk–Zvavitch, 2017).**
The linear order $O(n)$ in Koldobsky's discrete slicing inequality is optimal up to a constant
factor: there exists an absolute constant $c > 0$ (witnessed by the unit cross-polytope $B_1^n$
with $c = \frac{1}{2e}$) such that for every $n \ge 2$, there exists a compact, convex,
origin-symmetric set $K \subset \mathbb{R}^n$ whose integer lattice points span $\mathbb{R}^n$
satisfying
$$c n \operatorname{vol}_n(K)^{1/n} |K \cap y^\perp \cap \mathbb{Z}^n| \le |K \cap \mathbb{Z}^n|$$
for every nonzero vector $y \in \mathbb{R}^n$. -/
theorem koldobsky_discrete_slicing_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∃ (K : Set (EuclideanSpace ℝ (Fin n))),
        Convex ℝ K ∧ IsCompact K ∧ (∀ x ∈ K, -x ∈ K) ∧
        Submodule.span ℝ (K ∩ intLattice n) = ⊤ ∧
        ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 →
          c * (n : ℝ) * (volume.real K) ^ ((1 : ℝ) / n) *
            ((K ∩ centralHyperplane y ∩ intLattice n).ncard : ℝ) ≤
            ((K ∩ intLattice n).ncard : ℝ) := by
  refine ⟨(2 * Real.exp 1)⁻¹, by positivity, ?_⟩
  intro n hn
  refine ⟨cross n, cross_convex n, cross_compact n, ?_, cross_span n, ?_⟩
  · intro x hx
    simpa [cross] using hx
  intro y _
  -- With this constant, inclusion alone suffices to compare the two point counts.
  have h : (2 * Real.exp 1)⁻¹ * (n : ℝ) * (volume.real (cross n)) ^ ((1 : ℝ) / n) ≤ 1 := by
    rw [mul_assoc, inv_mul_le_iff₀ (by positivity), mul_one]
    exact cross_volume_bound hn
  apply (mul_le_of_le_one_left (by positivity) h).trans
  have hsub : cross n ∩ centralHyperplane y ∩ intLattice n ⊆ cross n ∩ intLattice n :=
    fun _ hx => ⟨hx.1.1, hx.2⟩
  exact_mod_cast Set.ncard_le_ncard hsub (cross_finite n)

end KoldobskyLower

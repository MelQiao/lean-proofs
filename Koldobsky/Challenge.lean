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
public import Mathlib

/-!
# Linear lower bound for Koldobsky's discrete slicing problem

Adapted from `FormalConjectures/Paper/KoldobskyDiscreteSlicing.lean` in
google-deepmind/formal-conjectures at 685248b9d6c7d694d8f07fa39723ebd7d4c32768.
The two bounds use separate namespaces with the same lattice and section definitions.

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
  sorry

end KoldobskyLower

/-!
# Freyer–Henk's polynomial bound, Corollary 1.2

Source: https://arxiv.org/abs/2303.15976.
Adapted from FormalConjectures/Paper/KoldobskyDiscreteSlicing.lean at
685248b9d6c7d694d8f07fa39723ebd7d4c32768.
-/

open MeasureTheory

namespace KoldobskyUpper

/-- The standard integer lattice $\mathbb{Z}^n \subset \mathbb{R}^n$. -/
def intLattice (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Set.range fun z : Fin n → ℤ => WithLp.toLp 2 fun i => (z i : ℝ)

/-- The central hyperplane $y^\perp = \{x \in \mathbb{R}^n : \langle x, y \rangle = 0\}$
orthogonal to $y$. -/
def centralHyperplane {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | inner ℝ x y = 0}

/-- **Unconditional polynomial upper bound (Freyer–Henk, 2024).**
There exists an absolute constant $C > 0$ such that for every dimension $n \ge 2$ and every
compact, convex, origin-symmetric set $K \subset \mathbb{R}^n$ whose integer lattice points
$K \cap \mathbb{Z}^n$ span $\mathbb{R}^n$, there exists a nonzero vector $y \in \mathbb{R}^n$
such that
$$|K \cap \mathbb{Z}^n| \le C n^3 (\log n)^2 \operatorname{vol}_n(K)^{1/n}
  |K \cap y^\perp \cap \mathbb{Z}^n|.$$ -/
theorem koldobsky_discrete_slicing_freyer_henk :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (K : Set (EuclideanSpace ℝ (Fin n))),
        Convex ℝ K → IsCompact K → (∀ x ∈ K, -x ∈ K) →
        Submodule.span ℝ (K ∩ intLattice n) = ⊤ →
        ∃ y : EuclideanSpace ℝ (Fin n), y ≠ 0 ∧
          ((K ∩ intLattice n).ncard : ℝ) ≤
            C * (n : ℝ) ^ 3 * (Real.log n) ^ 2 * (volume.real K) ^ ((1 : ℝ) / n) *
              ((K ∩ centralHyperplane y ∩ intLattice n).ncard : ℝ) := by
  sorry

end KoldobskyUpper

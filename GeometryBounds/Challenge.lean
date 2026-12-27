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

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Lattice.Nat
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Planar distances and lattice sections

Definitions and statements adapted from Formal Conjectures.
The source revisions are identified below and in the project README.
-/

@[expose] public section

/-!
# The Erdős–Pach upper bound in Erdős problem 956

Adapted from google-deepmind/formal-conjectures at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63,
FormalConjectures/ErdosProblems/956.lean.
-/

section


open Filter Asymptotics

namespace Erdos956Upper

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Minimum Euclidean distance between the sets $C+x$ and $C+y$.
The configurations below require `C.Nonempty`, so neither infimum is empty. -/
noncomputable def translateDistance (C : Set Plane) (x y : Plane) : ℝ :=
  ⨅ c : C, ⨅ d : C, dist (c.1 + x) (d.1 + y)

/-- A family of pairwise disjoint translates of one nonempty compact convex set.
Lower-dimensional convex sets are allowed. -/
def IsConfiguration (C : Set Plane) (X : Finset Plane) : Prop :=
  C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint ((· + x) '' C) ((· + y) '' C)

open scoped Classical in
/-- The unordered pairs of distinct centers whose translates have set-distance one. -/
noncomputable def unitPairs (C : Set Plane) (X : Finset Plane) : Finset (Finset Plane) :=
  (X.powersetCard 2).filter fun e =>
    ∃ x y : Plane, x ≠ y ∧ e = {x, y} ∧ translateDistance C x y = 1

/-- The maximum number of unordered unit-distance pairs among $n$ disjoint convex translates.
The attainable counts are bounded by $\binom{n}{2}$, so their supremum is a maximum. -/
noncomputable def h (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ C : Set Plane, ∃ X : Finset Plane,
    X.card = n ∧ IsConfiguration C X ∧ (unitPairs C X).card = m}

theorem erdos_956.variants.erdos_pach_upper :
    (fun n : ℕ ↦ (h n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ ((4 : ℝ) / 3) := by
  sorry

end Erdos956Upper

end

/-
Adapted definitions and target from google-deepmind/formal-conjectures
d3dbc6f0a6e87ee69238d653b045db30ca5a6c63, FormalConjecturesForMathlib/Geometry/Metric.lean
and FormalConjectures/ErdosProblems/1208.lean. Standalone namespace and imports.
-/

/-!
# Erdős 1208, planar upper bound

Lee, Pohoata and Zhu, *The Minkowski grid has robustly many repeated distances*,
[arXiv:2607.05374v1](https://arxiv.org/abs/2607.05374v1), Corollary 3(3).
-/

section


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

end

/-!
# Linear lower bound for Koldobsky's discrete slicing problem

Adapted from `FormalConjectures/Paper/KoldobskyDiscreteSlicing.lean` in
google-deepmind/formal-conjectures at 685248b9d6c7d694d8f07fa39723ebd7d4c32768.
The two bounds use separate namespaces with the same lattice and section definitions.

Source: M. Alexander, M. Henk and A. Zvavitch, *A discrete version of Koldobsky's
slicing inequality*, [arXiv:1511.02702](https://arxiv.org/abs/1511.02702).
-/

section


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

export KoldobskyLower (intLattice centralHyperplane)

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

end

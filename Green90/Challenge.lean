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

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.Order.SymmDiff
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Uniform obstruction for Green's problem 90

Definitions and statement adapted from Formal Conjectures, GreensOpenProblems/90.lean
at 685248b9d6c7d694d8f07fa39723ebd7d4c32768.
The mathematical result is due to Jie Ma, Quanyu Tang and Max Wenqiang Xu,
[Almost Affine Invariance Over Prime Fields](https://arxiv.org/abs/2605.13454),
Proposition 2.1.
-/

@[expose] public section

open Filter
open scoped symmDiff

namespace Green90Obstruction

/-- The image of $A$ under $x \mapsto ax+b$ in $\mathbb Z/p\mathbb Z$. -/
def affineImage {p : ℕ} (A : Finset (ZMod p)) (a b : ZMod p) : Finset (ZMod p) :=
  A.image fun x ↦ a * x + b

/-- The maximum of $|A \mathbin{\triangle} (aA+b)|$ over integer coefficients
$1 \le |a| \le K$, $|b| \le K$ with $p \nmid a$. The empty maximum is zero. -/
def maxAffineError {p : ℕ} (A : Finset (ZMod p)) (K : ℕ) : ℕ :=
  let box := (Finset.range (2 * K + 1)).image fun (i : ℕ) ↦ (i : ℤ) - K
  (box.filter fun a ↦ ¬ (p : ℤ) ∣ a).sup fun a ↦
    box.sup fun b ↦ (A ∆ affineImage A a b).card

/-- The filter in which the prime modulus tends to infinity. -/
def primesAtTop : Filter Nat.Primes := comap ((↑) : Nat.Primes → ℕ) atTop

/-- The uniform obstruction from [MTX26, Proposition 2.1]. For every fixed $c>0$, some
$\varepsilon>0$ works for all sufficiently large primes. If $K \ge c\log p$, every set
within $\varepsilon$ of half density has normalized error greater than $\varepsilon$. -/
theorem green_90.variants.obstruction (c : ℝ) (hc : 0 < c) :
    ∃ ε > (0 : ℝ), ∀ᶠ (p : Nat.Primes) in primesAtTop, ∀ (K : ℕ+) (A : Finset (ZMod p)),
      c * Real.log (p : ℝ) ≤ (K : ℝ) → |(A.card : ℝ) / (p : ℝ) - 1 / 2| ≤ ε →
      ε < (maxAffineError A K : ℝ) / (p : ℝ) := by
  sorry

end Green90Obstruction

/-!
# Green's problem 90, construction

Statement and definitions adapted from Formal Conjectures, commit
685248b9d6c7d694d8f07fa39723ebd7d4c32768, FormalConjectures/GreensOpenProblems/90.lean.
Mathematical source: Jie Ma, Quanyu Tang and Max Wenqiang Xu,
*Almost Affine Invariance Over Prime Fields: Green Problem 90*,
https://arxiv.org/abs/2605.13454, Proposition 3.1.

-/

open Filter Asymptotics Finset
open scoped Topology symmDiff

namespace Green90Construction

/-- The image of $A$ under $x \mapsto ax+b$ in $\mathbb Z/p\mathbb Z$. -/
def affineImage {p : ℕ} (A : Finset (ZMod p)) (a b : ZMod p) : Finset (ZMod p) :=
  A.image fun x ↦ a * x + b

/-- The maximum of $|A \mathbin{\triangle} (aA+b)|$ over integer coefficients
$1 \le |a| \le K$, $|b| \le K$ with $p \nmid a$. The empty maximum is zero. -/
def maxAffineError {p : ℕ} (A : Finset (ZMod p)) (K : ℕ) : ℕ :=
  let box := (Finset.range (2 * K + 1)).image fun (i : ℕ) ↦ (i : ℤ) - K
  (box.filter fun a ↦ ¬ (p : ℤ) ∣ a).sup fun a ↦
    box.sup fun b ↦ (A ∆ affineImage A a b).card

/-- A nonzero multiplier gives an affine permutation of a prime field. -/
theorem card_affineImage {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) : (affineImage A a b).card = A.card := by
  apply Finset.card_image_of_injective
  intro x y h
  exact mul_left_cancel₀ ha (add_right_cancel h)

/-- For an affine permutation, symmetric difference counts twice the points lost from $A$. -/
theorem card_symmDiff_affineImage {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) :
    (A ∆ affineImage A a b).card = 2 * (A \ affineImage A a b).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
    Finset.card_sdiff_comm (card_affineImage A ha b), two_mul]

/-- The filter in which the prime modulus tends to infinity. -/
def primesAtTop : Filter Nat.Primes := comap ((↑) : Nat.Primes → ℕ) atTop

/-- Some family of sets has density tending to $1/2$ and normalized maximum error tending to
zero as $p$ runs through the primes. Both limits concern the same family. -/
def AdmitsAlmostInvariantSets (K : Nat.Primes → ℕ+) : Prop :=
  ∃ A : (p : Nat.Primes) → Finset (ZMod p),
    Tendsto (fun p ↦ ((A p).card : ℝ) / (p : ℝ)) primesAtTop (𝓝 (1 / 2 : ℝ)) ∧
    Tendsto (fun p ↦ (maxAffineError (A p) (K p) : ℝ) / (p : ℝ)) primesAtTop (𝓝 0)

/-- [Ma–Tang–Xu, Proposition 3.1] Every cutoff of order o(log p) is admissible. -/
theorem green_90.variants.construction (K : Nat.Primes → ℕ+)
    (hK : (fun p ↦ (K p : ℝ)) =o[primesAtTop] (fun p ↦ Real.log (p : ℝ))) :
    AdmitsAlmostInvariantSets K := by
  sorry

end Green90Construction

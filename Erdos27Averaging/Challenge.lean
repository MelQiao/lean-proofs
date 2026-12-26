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

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Set.Nat

/-!
# Averaging for Erdős problem 27

The averaging bound is stated at https://www.erdosproblems.com/27.
Definitions and target adapted from google-deepmind/formal-conjectures,
revision d3dbc6f0a6e87ee69238d653b045db30ca5a6c63, files
`FormalConjecturesForMathlib/Data/Set/Density.lean` and
`FormalConjectures/ErdosProblems/27.lean`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos27Averaging

namespace Set

open _root_.Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.

This definition was inspired from https://github.com/b-mehta/unit-fractions
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
A set `S` in an order `β` where all intervals bounded above are finite is said to have
density `α : ℝ` (relative to a set `A`) if the proportion of `x ∈ S` such that `x < n`
in `A` tends to `α` as `n → ∞`.

When `β = ℕ` this by default defines the natural density of a set
(i.e., relative to all of `ℕ`).
-/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => partialDensity S A b) atTop (𝓝 α)

end Set

/-- The natural numbers that satisfy none of the congruences $x \equiv a(n) \pmod{n}$ for
$n \in S$. -/
def uncovered (S : Finset ℕ) (a : ℕ → ℕ) : Set ℕ :=
  {x | ∀ n ∈ S, ¬ x ≡ a n [MOD n]}

/-- A finite set of distinct moduli `S` with residues `a` is an $\varepsilon$-almost covering
system if the set of integers that satisfy none of the congruences has density at most
$\varepsilon$. -/
def IsAlmostCovering (ε : ℝ) (S : Finset ℕ) (a : ℕ → ℕ) : Prop :=
  ∃ d ≤ ε, Set.HasDensity (uncovered S a) d

/--
By a simple averaging argument, the moduli in $[m_1, m_2]$ have a choice of residues which forms
an $\varepsilon(m_1, m_2)$-almost covering system, where
$\varepsilon(m_1, m_2) = \prod_{m_1 \leq m \leq m_2} (1 - 1/m)$.
-/
theorem erdos_27.variants.averaging (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) :
    ∃ a : ℕ → ℕ, IsAlmostCovering (∏ m ∈ Finset.Icc m₁ m₂, (1 - 1 / (m : ℝ)))
      (Finset.Icc m₁ m₂) a := by
  sorry

end Erdos27Averaging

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

public import Mathlib

/-!
# An exponential codimension bound for Green's Problem 89

Definitions and statement adapted from `FormalConjectures/GreensOpenProblems/89.lean`
and `FormalConjecturesForMathlib/Data/ZMod/Fp.lean` in google-deepmind/formal-conjectures
at revision `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`.

Ben Green credits the bound to Freddie Manners in *100 Open Problems*,
[Problem 89](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=42).
See also Green and Sanders, [Fourier uniformity on subspaces](https://arxiv.org/abs/1510.08739).
-/

@[expose] public section

namespace Green89Exponential

/-- `𝔽 p n` is the vector space `(Z/pZ)^n`. When `p` is prime, this is $\mathbb{F}_p^n$. -/
abbrev 𝔽 (p n : ℕ) := Fin n → ZMod p

/-- `𝔽₂ n` is the vector space $\mathbb{F}_2^n$. -/
abbrev 𝔽₂ (n : ℕ) := 𝔽 2 n

variable {n : ℕ}

/-- The proportion of the points of the linear subspace $V$ that lie in $A$. -/
noncomputable def subspaceDensity (A : Set (𝔽₂ n)) (V : Submodule (ZMod 2) (𝔽₂ n)) : ℝ :=
  ((V : Set (𝔽₂ n)) ∩ A).ncard / ((V : Set (𝔽₂ n)).ncard : ℝ)

/-- Restricting to any hyperplane of $V$ changes the density by at most $\varepsilon$. -/
def IsCodimOneStable (A : Set (𝔽₂ n)) (V : Submodule (ZMod 2) (𝔽₂ n)) (ε : ℝ) : Prop :=
  ∀ W ≤ V, Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V →
    |subspaceDensity A V - subspaceDensity A W| ≤ ε

/-- A codimension budget $B$ works in every ambient dimension $n>B$. -/
def IsCodimBound (ε B : ℝ) : Prop :=
  ∀ (n : ℕ), B < n → ∀ A : Set (𝔽₂ n), ∃ V : Submodule (ZMod 2) (𝔽₂ n),
    0 < Module.finrank (ZMod 2) V ∧
      ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ) ≤ B ∧ IsCodimOneStable A V ε

/-- Manners' exponential bound for the codimension of a stable linear subspace. -/
theorem green_89.variants.exponential :
    ∃ C > (0 : ℝ), ∃ k : ℕ, 0 < k ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      IsCodimBound ε ((2 : ℝ) ^ (C * ε⁻¹ ^ k)) := by
  sorry

end Green89Exponential

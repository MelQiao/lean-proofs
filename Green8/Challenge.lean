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

public import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

/-!
# Behrend's lower bound for deletion in Green's problem 8

Choose a progression-free set S in [2n,3n) with the size guaranteed by Behrend's bound.
In the union of S with its doubles, all solutions are of the form x + x = 2x for x in S.
Each such pair of elements requires a separate deletion.

See F. A. Behrend (1946), https://doi.org/10.1073/pnas.32.12.331, and
B. Green (2005), section 7, https://arxiv.org/abs/math/0310476.
Definitions and statement adapted from google-deepmind/formal-conjectures,
FormalConjectures/GreensOpenProblems/8.lean at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63.
-/

@[expose] public section

namespace Green8Behrend

/-- The number of ordered triples $(x,y,z) \in A^3$ with $x+y=z$, including $x=y$. -/
def schurCount (A : Finset ℕ) : ℕ :=
  ((A.product A).filter (fun p ↦ p.1 + p.2 ∈ A)).card

/-- The minimum number of elements to delete from $A$ to leave a sum-free subset. -/
def minDeletions (A : Finset ℕ) : ℕ :=
  A.card - (A.powerset.filter (fun B ↦ schurCount B = 0)).sup Finset.card

/-- For arbitrarily large $N$, a subset with at most $N$ solutions can require at least
$N \exp(-C\sqrt{\log N})$ deletions. Behrend's construction rules out a deletion bound that
decays as any positive power of the solution density [Be46], [Gr05, Section 7]. -/
theorem green_8.variants.behrend_lower :
    ∃ C > (0 : ℝ), ∀ M : ℕ, ∃ N ≥ max M 2, ∃ A ⊆ Finset.Icc 1 N,
      schurCount A ≤ N ∧
        (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (minDeletions A : ℝ) := by
  sorry

end Green8Behrend

/-!
# Green 8, qualitative removal of Schur triples

The definitions and statement are adapted from FormalConjectures/GreensOpenProblems/8.lean
at google-deepmind/formal-conjectures revision d3dbc6f0a6e87ee69238d653b045db30ca5a6c63.
See B. Green, [Corollary 1.6](https://arxiv.org/abs/math/0310476).
-/

namespace Green8Qualitative

/-- The number of ordered triples $(x,y,z) \in A^3$ with $x+y=z$, including $x=y$. -/
def schurCount (A : Finset ℕ) : ℕ :=
  ((A.product A).filter (fun p ↦ p.1 + p.2 ∈ A)).card

/-- The minimum number of elements to delete from $A$ to leave a sum-free subset. -/
def minDeletions (A : Finset ℕ) : ℕ :=
  A.card - (A.powerset.filter (fun B ↦ schurCount B = 0)).sup Finset.card

/-- Every subset of $\{1,\dots,N\}$ with at most $\varepsilon N^2$ Schur triples can be made
sum-free by deleting at most $\eta N$ elements. -/
def RemovalBound (ε η : ℝ) : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (schurCount A : ℝ) ≤ ε * (N : ℝ) ^ 2 → (minDeletions A : ℝ) ≤ η * N

/-- For every positive deletion tolerance, a sufficiently small density of Schur triples
suffices [Gr05, Corollary 1.6]. -/
theorem green_8.variants.qualitative :
    ∀ η > (0 : ℝ), ∃ ε > (0 : ℝ), RemovalBound ε η := by
  sorry

end Green8Qualitative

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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Perfect one-factorizations of complete graphs of order p + 1

We use the [GK construction](https://users.monash.edu.au/~iwanless/papers/P1FfamiliesJCTA.pdf#page=3)
of §1.1. See also [Wa97], Wallis, *One-factorizations*, Chapter 16 (1997).
Label the vertices by the residues modulo p and one extra point ∞. Colour a finite
edge by its endpoint sum and an edge from ∞ to x by 2x. Two reflections of distinct
colours compose to translation by a nonzero residue. This reaches all finite vertices
since p is prime. A reflection fixing its input needs no edge for reachability.

Definitions and statement adapted from google-deepmind/formal-conjectures,
FormalConjectures/Wikipedia/OneFactorization.lean at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63.
-/

@[expose] public section

open SimpleGraph

namespace PerfectPrimePlusOne

/-- A 1-factorization of the complete graph $K_m$: a colouring of its edges with $m - 1$ colours
such that edges with a common end have different colours. Each colour class is then a perfect
matching. -/
def IsOneFactorization {m : ℕ} (c : Sym2 (Fin m) → Fin (m - 1)) : Prop :=
  ∀ u v w, u ≠ v → u ≠ w → v ≠ w → c s(u, v) ≠ c s(u, w)

/-- A perfect 1-factorization of $K_m$: a 1-factorization in which the union of any two colour
classes is connected. The union of two perfect matchings is a disjoint union of even cycles, so
it is connected exactly when it is a Hamiltonian cycle. -/
def IsPerfectOneFactorization {m : ℕ} (c : Sym2 (Fin m) → Fin (m - 1)) : Prop :=
  IsOneFactorization c ∧
    ∀ i j, i ≠ j → (SimpleGraph.fromRel fun u v ↦ c s(u, v) = i ∨ c s(u, v) = j).Connected

/--
$K_{p+1}$ has a perfect 1-factorization for every odd prime $p$ [Wa97].
-/
theorem perfect_one_factorization_conjecture.variants.prime_add_one (p : ℕ) (hp : p.Prime)
    (hodd : Odd p) : ∃ c : Sym2 (Fin (p + 1)) → Fin (p + 1 - 1), IsPerfectOneFactorization c := by
  sorry

end PerfectPrimePlusOne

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

public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.BigOperators.Group.List.Defs

/-!
# The Davenport constant of a product of two cyclic groups

Definitions and statement adapted from google-deepmind/formal-conjectures,
`FormalConjectures/Paper/DavenportConstantRankThree.lean`, revision
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`.

J. E. Olson, *A combinatorial problem on finite Abelian groups, II*,
J. Number Theory 1 (1969), 195–199.
[doi:10.1016/0022-314X(69)90037-7](https://doi.org/10.1016/0022-314X(69)90037-7)
-/

@[expose] public section

namespace DavenportRankTwo

/-- A sequence `s : List G` contains a nonempty zero-sum subsequence. -/
def HasNonemptyZeroSumSublist {G : Type*} [AddCommGroup G] (s : List G) : Prop :=
  ∃ t : List G, t.Sublist s ∧ t ≠ [] ∧ t.sum = 0

/-- The Davenport constant $\mathsf{D}(G)$ of an additive abelian group $G$: the least natural
number $d$ such that every list over $G$ of length at least $d$ has a nonempty zero-sum sublist. -/
noncomputable def davenportConstant (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {d : ℕ | ∀ s : List G, d ≤ s.length → HasNonemptyZeroSumSublist s}

/--
**Olson's theorem for rank-two finite abelian groups** (Olson 1969).

For all positive integers $n_1, n_2 \ge 1$ with $n_1 \mid n_2$,
$$
  \mathsf{D}(\mathbb{Z}/n_1\mathbb{Z} \times \mathbb{Z}/n_2\mathbb{Z}) = n_1 + n_2 - 1.
$$
-/
theorem davenport_constant_rank_three.variants.rank_two (n₁ n₂ : ℕ)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (h12 : n₁ ∣ n₂) :
    davenportConstant (ZMod n₁ × ZMod n₂) = n₁ + n₂ - 1 := by
  sorry

end DavenportRankTwo

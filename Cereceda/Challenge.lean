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

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Card

/-!
# The many-colours bound for Cereceda's conjecture

Adapted from google-deepmind/formal-conjectures at
`685248b9d6c7d694d8f07fa39723ebd7d4c32768`, FormalConjectures/Wikipedia/CerecedaConjecture.lean and
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degeneracy.lean.
This variant has its own namespace and definitions.

[BH19] Nicolas Bousquet and Marc Heinrich,
[A polynomial version of Cereceda's conjecture](https://arxiv.org/abs/1903.05619),
Theorems 1 and 6.
-/

@[expose] public section

open SimpleGraph

namespace CerecedaMany

open scoped Classical in
/-- The neighbours of `v` lying inside `s`. -/
noncomputable def neighborsWithin {V : Type*} (H : SimpleGraph V) (s : Finset V) (v : V) :
    Finset V := s.filter (H.Adj v)

/-- `H` is `r`-degenerate when every induced subgraph has a vertex of degree at most `r`, that is,
every nonempty vertex set contains a vertex with at most `r` neighbours inside it. -/
def IsDegenerate {V : Type*} (H : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, (neighborsWithin H s v).card ≤ r

variable {V : Type*}

/-- `α` is a proper colouring of `G`. -/
def IsProper (G : SimpleGraph V) {ℓ : ℕ} (α : V → Fin ℓ) : Prop :=
  ∀ u v, G.Adj u v → α u ≠ α v

/-- The proper colourings `α` and `β` of `G` are joined by at most `m` recolouring steps: there
is a sequence of `m + 1` proper colourings from `α` to `β` in which consecutive colourings differ
at no more than one vertex. -/
def ReachableIn (G : SimpleGraph V) {ℓ : ℕ} (α β : V → Fin ℓ) (m : ℕ) : Prop :=
  ∃ f : Fin (m + 1) → V → Fin ℓ, f 0 = α ∧ f (Fin.last m) = β ∧ (∀ i, IsProper G (f i)) ∧
    ∀ i : Fin m, ∀ u v, f i.castSucc u ≠ f i.succ u → f i.castSucc v ≠ f i.succ v → u = v

/--
Bousquet and Heinrich [BH19, Theorem 1] proved that $O(n^2)$ recolouring steps suffice when the
number $\ell$ of colours is at least $(3d+3)/2$. The constant is uniform: it depends on neither
$d$ nor $\ell$.
-/
theorem cereceda_conjecture.variants.many_colours :
    ∃ C : ℕ, ∀ d ℓ : ℕ, 3 * d + 3 ≤ 2 * ℓ → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      IsDegenerate G d → ∀ α β : Fin n → Fin ℓ, IsProper G α → IsProper G β →
        ReachableIn G α β (C * n ^ 2) := by
  sorry

end CerecedaMany

/-!
# The polynomial bound for Cereceda's conjecture

Adapted from google-deepmind/formal-conjectures at
`685248b9d6c7d694d8f07fa39723ebd7d4c32768`, FormalConjectures/Wikipedia/CerecedaConjecture.lean and
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degeneracy.lean.
This variant has its own namespace and definitions.

[BH19] Nicolas Bousquet and Marc Heinrich,
[A polynomial version of Cereceda's conjecture](https://arxiv.org/abs/1903.05619),
Theorems 1 and 6.
-/

open SimpleGraph

namespace CerecedaPolynomial

open scoped Classical in
/-- The neighbours of `v` lying inside `s`. -/
noncomputable def neighborsWithin {V : Type*} (H : SimpleGraph V) (s : Finset V) (v : V) :
    Finset V := s.filter (H.Adj v)

/-- `H` is `r`-degenerate when every induced subgraph has a vertex of degree at most `r`, that is,
every nonempty vertex set contains a vertex with at most `r` neighbours inside it. -/
def IsDegenerate {V : Type*} (H : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, (neighborsWithin H s v).card ≤ r

variable {V : Type*}

/-- `α` is a proper colouring of `G`. -/
def IsProper (G : SimpleGraph V) {ℓ : ℕ} (α : V → Fin ℓ) : Prop :=
  ∀ u v, G.Adj u v → α u ≠ α v

/-- The proper colourings `α` and `β` of `G` are joined by at most `m` recolouring steps: there
is a sequence of `m + 1` proper colourings from `α` to `β` in which consecutive colourings differ
at no more than one vertex. -/
def ReachableIn (G : SimpleGraph V) {ℓ : ℕ} (α β : V → Fin ℓ) (m : ℕ) : Prop :=
  ∃ f : Fin (m + 1) → V → Fin ℓ, f 0 = α ∧ f (Fin.last m) = β ∧ (∀ i, IsProper G (f i)) ∧
    ∀ i : Fin m, ∀ u v, f i.castSucc u ≠ f i.succ u → f i.castSucc v ≠ f i.succ v → u = v

/--
Bousquet and Heinrich [BH19] proved a polynomial bound: $O(n^{d+1})$ recolouring steps suffice.
-/
theorem cereceda_conjecture.variants.polynomial :
    ∀ d : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsDegenerate G d →
      ∀ α β : Fin n → Fin (d + 2), IsProper G α → IsProper G β →
        ReachableIn G α β (C * n ^ (d + 1)) := by
  sorry

end CerecedaPolynomial

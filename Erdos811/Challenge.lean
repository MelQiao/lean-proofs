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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.Set.Card

/-!
# The odd-colour construction for Erdős problem 811

We formalize Theorem 3.3 of M. Axenovich and F. C. Clemen,
[Rainbow subgraphs in edge-colored complete graphs](https://arxiv.org/abs/2209.13867).
We use their colouring (1) and the product construction of Lemma 2.2.
A direct count of differences supplies the bounds needed in Lemma 3.2.

In the base graph take a rainbow clique and let `A` be its vertices other than the centre.
For each `b ∈ A`, discard all ordered pairs `(b, a)` for which `a + x = b + b` for some
`x ∈ A`. Doubling is injective, so the only diagonal solution is `a = x = b`. At most
one unordered edge can supply two more endpoints, and none can if the centre is present.
On retained pairs, equality of differences `a - b = c - d` gives `a + d = c + b`.
Both sums represent edges, so the rainbow condition identifies the pairs. Hence at
most `ℓ` pairs remain. In either case the full clique size `t` satisfies `t² ≤ ℓ + 3t`.

In a product, all edges between two fixed blocks have the same colour. A rainbow
clique is therefore contained in a block or projects injectively to a rainbow clique
on the blocks. This preserves the size bound, which excludes the stated floor.

The definitions of balance and rainbow copies and the statement below are adapted from
google-deepmind/formal-conjectures at 685248b9d6c7d694d8f07fa39723ebd7d4c32768,
FormalConjectures/ErdosProblems/811.lean and
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean.
-/

@[expose] public section

open SimpleGraph

namespace AxenovichClemen

/-- Every vertex has the same number of neighbours of each colour. -/
def IsBalanced {n m : ℕ} (C : TopEdgeLabeling (Fin n) (Fin m)) : Prop :=
  ∀ (i : Fin m) (v : Fin n), ((C.labelGraph i).neighborSet v).ncard = (n - 1) / m

/-- Distinct edges of the source graph have distinct colours. -/
def IsRainbow {α V K : Type*} {H : SimpleGraph α} {G : SimpleGraph V} (f : H →g G)
    (c : G.EdgeLabeling K) : Prop :=
  Function.Injective (c.pullback f)

/-- Axenovich and Clemen, Theorem 3.3. For odd `ℓ ≥ 3` there is a balanced
`ℓ`-colouring of the complete graph on `(ℓ + 1)^k` vertices without a rainbow
clique of size `⌊√ℓ + 7/2⌋`. -/
theorem erdos_811.variants.axenovich_clemen (ℓ k : ℕ) (hℓ : 3 ≤ ℓ) (hodd : Odd ℓ) (hk : 1 ≤ k) :
    ∃ C : TopEdgeLabeling (Fin ((ℓ + 1) ^ k)) (Fin ℓ), IsBalanced C ∧
      ∀ f : (⊤ : SimpleGraph (Fin ⌊Real.sqrt ℓ + 7 / 2⌋₊)).Copy ⊤, ¬ IsRainbow f.toHom C := by
  sorry

end AxenovichClemen

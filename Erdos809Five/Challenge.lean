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

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# The five-cycle variant of Erdős problem 809

Adapted from google-deepmind/formal-conjectures at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63,
FormalConjectures/ErdosProblems/809.lean and
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean.
-/

@[expose] public section

namespace Erdos809Five

open SimpleGraph Filter

/-- Distinct edges of the source graph have distinct colours. -/
def IsRainbow {α V K : Type*} {H : SimpleGraph α} {G : SimpleGraph V} (f : H →g G)
    (c : G.EdgeLabeling K) : Prop :=
  Function.Injective (c.pullback f)

/-- Minimum number of colours needed to make all copies of H rainbow. -/
noncomputable def strongChromaticNum {α : Type*} (H : SimpleGraph α) (n e : ℕ) : ℕ :=
  sInf {r | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = e ∧
    ∃ c : G.EdgeLabeling (Fin r), ∀ f : H.Copy G, IsRainbow f.toHom c}

/-- The exact five-cycle result of Erdős and Simonovits, reported by
Burr, Erdős, Graham and Sós (1989), §4. -/
theorem erdos_809.variants.five_cycle :
    ∀ᶠ n in atTop, strongChromaticNum (cycleGraph 5) n (n ^ 2 / 4 + 1) = n / 2 + 3 := by
  sorry

end Erdos809Five

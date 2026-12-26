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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Lattice.Nat
public import Solution.Bags
public import Solution.Complete

/-!
# A linear lower bound for the pathwidth of cubic graphs

The definitions and statement are from google-deepmind/formal-conjectures,
revision d3dbc6f0a6e87ee69238d653b045db30ca5a6c63,
FormalConjectures/Wikipedia/CubicPathwidth.lean. The bound appears in F. V. Fomin
and K. Høie, *Pathwidth of cubic graphs and exact algorithms*, IPL 97 (2006), 191–196.

The argument uses three perfect matchings between parts of size 6t.
A counting argument forces more than t edges across any cut bisecting the
left part. Switching removes parallel edges while preserving the support,
at the cost of fourteen vertices. In a path decomposition each edge has a
time, namely a bag containing it. Split the edges at the median of the left
vertices' median incident times. Each vertex votes with its majority of
edges. Charge each crossing edge to its minority endpoint, which must
occur in the splitting bag and receives at most one charge.
-/

@[expose] public section

open Filter SimpleGraph

namespace CubicPathwidthLower

variable {V : Type*} [Fintype V]

/-- `G` has a path decomposition of width at most `k`: bags `X 0, ..., X (m - 1)` of size at most
`k + 1` such that every vertex and every edge lies in some bag, and the bags that contain a given
vertex are consecutive. -/
def PathwidthLE (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (X : Fin m → Finset V), (∀ v, ∃ i, v ∈ X i) ∧
    (∀ v w, G.Adj v w → ∃ i, v ∈ X i ∧ w ∈ X i) ∧
    (∀ v (i j l : Fin m), i ≤ j → j ≤ l → v ∈ X i → v ∈ X l → v ∈ X j) ∧
    ∀ i, (X i).card ≤ k + 1

/-- The pathwidth of `G`. -/
noncomputable def pathwidth (G : SimpleGraph V) : ℕ :=
  sInf {k | PathwidthLE G k}

private theorem attained (G : SimpleGraph V) : PathwidthLE G (pathwidth G) := by
  apply Nat.sInf_mem (s := {k | PathwidthLE G k})
  refine ⟨Fintype.card V, ?_⟩
  exact ⟨1, fun _ ↦ Finset.univ, fun _ ↦ ⟨0, Finset.mem_univ _⟩,
    fun _ _ _ ↦ ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩,
    fun _ _ _ _ _ _ _ _ ↦ Finset.mem_univ _, fun _ ↦ by simp⟩

/--
For infinitely many $n$ there is a cubic graph on $n$ vertices with pathwidth at least
$0.082n$ [FH06].
-/
theorem cubic_pathwidth.variants.lower_bound :
    ∃ᶠ n : ℕ in atTop, ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 3 ∧ (0.082 : ℝ) * n ≤ pathwidth G := by
  rw [frequently_atTop]
  intro N
  let t := N + 100
  have ht : 100 ≤ t := by omega
  let n := 12 * t + 14
  obtain ⟨p, hp⟩ := exists_expanding t ht
  obtain ⟨G, d, L, R, hg, hl, hr, hdis, he⟩ := cubic_extension p (n := n)
    (by rw [Fintype.card_fin]; omega)
  refine ⟨n, by omega, G, d, hg, ?_⟩
  obtain ⟨m, X, _, hedge, hinterval, hsize⟩ := attained G
  obtain ⟨A, B, j, hA, hcut⟩ := cut_of_bags p L R hl hr hdis X
    (fun i y ↦ hedge _ _ (he i y)) hinterval (k := 3 * t) (by omega)
    (by rw [Fintype.card_fin]; omega)
  have hw : t ≤ pathwidth G :=
    Nat.le_of_lt_succ ((hp A B hA).trans_le (hcut.trans (hsize j)))
  have hn : 41 * n ≤ 500 * pathwidth G := by omega
  have hreal : (41 : ℝ) * n ≤ 500 * pathwidth G := by exact_mod_cast hn
  linarith

end CubicPathwidthLower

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
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith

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

open Finset

variable {n r : ℕ} {G : SimpleGraph (Fin n)}

/-- Endpoint form of the two possible types of collision on a five-cycle. -/
structure Paint (G : SimpleGraph (Fin n)) (r : ℕ) where
  col : Fin n → Fin n → Fin r
  symm : ∀ x y, col x y = col y x
  rainbow : ∀ ⦃a b c d e⦄, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a →
    a ≠ c → b ≠ d → c ≠ e → d ≠ a → e ≠ b →
    col a b ≠ col b c ∧ col a b ≠ col c d

lemma hasPaint (he : G.edgeSet.ncard ≠ 0) (C : G.EdgeLabeling (Fin r))
    (hc : ∀ f : (cycleGraph 5).Copy G, IsRainbow f.toHom C) :
    Nonempty (Paint G r) := by
  classical
  obtain ⟨z, hz⟩ := Set.nonempty_of_ncard_ne_zero he
  let col (x y : Fin n) := if h : G.Adj x y then C.get x y h else C ⟨z, hz⟩
  refine ⟨col, ?_, ?_⟩
  · intro x y
    by_cases h : G.Adj x y
    · simp only [col, dite_eq_left h, dite_eq_left h.symm]
      exact EdgeLabeling.get_comm _ _ _
    · simp [col, h, mt Adj.symm h]
  intro a b c d e ab bc cd de ea ac bd ce da eb
  let g : Fin 5 → Fin n := ![a, b, c, d, e]
  have hinj : Function.Injective g := by
    intro i j h
    have := ab.ne
    have := bc.ne
    have := cd.ne
    have := de.ne
    have := ea.ne
    fin_cases i <;> fin_cases j <;> simp [g] at h ⊢ <;> grind
  have hom : ∀ ⦃i j⦄, (cycleGraph 5).Adj i j → G.Adj (g i) (g j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | assumption
      | apply Adj.symm; assumption
  let f : (cycleGraph 5).Copy G := ⟨⟨g, @hom⟩, hinj⟩
  have h := hc f
  simp only [col, dite_eq_left ab, dite_eq_left bc, dite_eq_left cd]
  constructor
  · intro h'
    have t := @h ⟨s(0, 1), by decide⟩ ⟨s(1, 2), by decide⟩ h'
    exact absurd (congrArg Subtype.val t) (by decide)
  · intro h'
    have t := @h ⟨s(0, 1), by decide⟩ ⟨s(2, 3), by decide⟩ h'
    exact absurd (congrArg Subtype.val t) (by decide)

variable (G) [DecidableRel G.Adj]

/-- Degree into a vertex set. -/
def deg (x : Fin n) (A : Finset (Fin n)) := #(A.filter (G.Adj x))

/-- Ordered edges from A to B, so internal edges are counted twice. -/
def arcs (A B : Finset (Fin n)) := ∑ x ∈ A, deg G x B

lemma arcs_eq (A B : Finset (Fin n)) :
    arcs G A B = #((A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2) := by
  simp only [arcs, deg, card_filter, sum_product]

lemma arcs_comm (A B : Finset (Fin n)) : arcs G A B = arcs G B A := by
  simp only [arcs, deg, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ if_congr (adj_comm G _ _) rfl rfl

lemma arcs_le (A B : Finset (Fin n)) : arcs G A B ≤ #A * #B := by
  rw [arcs_eq, ← card_product]
  exact card_filter_le _ _

lemma arcs_union {A B : Finset (Fin n)} (hd : Disjoint A B) (X : Finset (Fin n)) :
    arcs G (A ∪ B) X = arcs G A X + arcs G B X := sum_union hd

lemma arcs_split {A B : Finset (Fin n)} (hd : Disjoint A B) :
    arcs G (A ∪ B) (A ∪ B) = arcs G A A + 2 * arcs G A B + arcs G B B := by
  rw [arcs_union G hd, arcs_comm G A, arcs_comm G B (A ∪ B), arcs_union G hd,
    arcs_union G hd, arcs_comm G B A]
  omega

lemma arcs_univ : arcs G univ univ = 2 * G.edgeSet.ncard := by
  rw [arcs_eq, univ_product_univ, ← two_mul_card_edgeFinset, Set.ncard_eq_toFinset_card,
    Set.toFinite_toFinset]
  rfl

lemma deg_add {A B : Finset (Fin n)} (hd : Disjoint A B) (x : Fin n) :
    deg G x (A ∪ B) = deg G x A + deg G x B := by
  rw [deg, filter_union, card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]
  rfl

lemma part_card {A B : Finset (Fin n)} (hd : Disjoint A B) (hu : A ∪ B = univ) :
    #A + #B = n := by rw [← card_union_of_disjoint hd, hu, card_univ, Fintype.card_fin]

lemma prod_le {a b : ℕ} (hs : a + b = n) : a * b ≤ n ^ 2 / 4 := by
  apply Nat.le_div_iff_mul_le (by decide : 0 < 4) |>.mpr
  subst n
  rcases le_total a b with h | h <;> nlinarith [Nat.sub_add_cancel h,
    Nat.mul_self_le_mul_self h]

lemma arcs_trim (A X : Finset (Fin n)) :
    arcs G A A ≤ arcs G (A \ X) (A \ X) + 2 * arcs G (A ∩ X) A := by
  have hd : Disjoint (A \ X) (A ∩ X) := by simp [Finset.disjoint_left]; grind
  have hu : A \ X ∪ A ∩ X = A := by ext; simp
  have h := arcs_split G hd
  have h' := arcs_union G hd (A ∩ X)
  rw [hu] at h h'
  rw [arcs_comm G A (A ∩ X)] at h'
  omega

end Erdos809Five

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

open Finset
open scoped Classical

/-- The discrepancy of a periodic counting function from its linear term is periodic,
so it becomes negligible after division by the length of the prefix. -/
private theorem periodic_density (A : Set ℕ) [DecidablePred (· ∈ A)] {p : ℕ}
    (hp : 0 < p) (hA : Function.Periodic (fun x => x ∈ A) p) :
    Set.HasDensity A ((Nat.count (· ∈ A) p : ℝ) / p) := by
  let d := (Nat.count (· ∈ A) p : ℝ) / p
  let err (n : ℕ) := |(Nat.count (· ∈ A) n : ℝ) - n * d|
  have herr : Function.Periodic err p := by
    intro n
    have period : Nat.count (· ∈ A) (n + p) = Nat.count (· ∈ A) n + Nat.count (· ∈ A) p := by
      rw [Nat.count_add']
      have shift (x : ℕ) : (x + p ∈ A) = (x ∈ A) := hA x
      simp only [Nat.count_eq_card_filter_range, shift]
    have hd : (p : ℝ) * d = Nat.count (· ∈ A) p :=
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')
    unfold err
    rw [period, Nat.cast_add, Nat.cast_add, add_mul, hd, add_sub_add_right_eq_sub]
  obtain ⟨i, _, hi⟩ := (range p).exists_max_image err (nonempty_range_iff.mpr hp.ne')
  have hcard (n : ℕ) : (A ∩ Set.Iio n).ncard = Nat.count (· ∈ A) n := by
    rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [and_comm]
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter,
    Set.ncard_Iio_nat, hcard]
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (err i))
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.dist_eq, div_sub' (Nat.cast_ne_zero.mpr hn.ne'), abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (herr.map_mod_nat n).symm.le.trans (hi _ (mem_range.mpr (Nat.mod_lt n hp)))

/-- Among the residues modulo `m`, some class removes at least a `1 / m` share of `T`. -/
private theorem choose_residue (T : Finset ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ r < m, ((T.filter (fun x => x % m ≠ r)).card : ℝ) ≤
      (1 - 1 / (m : ℝ)) * T.card := by
  obtain ⟨r, hr, h⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := T) (t := range m) (f := fun x => x % m) (b := (T.card : ℝ) / m)
    (fun x _ => mem_range.mpr (Nat.mod_lt x hm)) (nonempty_range_iff.mpr hm.ne')
    (by rw [card_range, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')])
  refine ⟨r, mem_range.mp hr, ?_⟩
  have total := congrArg (Nat.cast : ℕ → ℝ)
    (card_filter_add_card_filter_not (s := T) (fun x => x % m = r))
  rw [Nat.cast_add] at total
  rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
  exact le_sub_iff_add_le'.mpr ((add_le_add_left h _).trans_eq total)

/-- Add one modulus at a time, averaging over the points still uncovered in a prefix. -/
private theorem prefix_bound (N : ℕ) (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m) :
    ∃ a : ℕ → ℕ, ((range N).filter (· ∈ uncovered S a)).card ≤
      (∏ m ∈ S, (1 - 1 / (m : ℝ))) * N := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [uncovered]⟩
  | @insert m S hm ih =>
    have hpos := hS m (mem_insert_self _ _)
    obtain ⟨a, ha⟩ := ih (fun k hk => hS k (mem_insert_of_mem hk))
    let T := (range N).filter (· ∈ uncovered S a)
    obtain ⟨r, hr, h⟩ := choose_residue T hpos
    refine ⟨Function.update a m r, ?_⟩
    have hT : (range N).filter (· ∈ uncovered (insert m S) (Function.update a m r)) =
        T.filter (fun x => x % m ≠ r) := by
      ext x
      have hupdate (k : ℕ) (hk : k ∈ S) : Function.update a m r k = a k :=
        Function.update_of_ne (ne_of_mem_of_not_mem hk hm) _ _
      unfold T
      rw [mem_filter, mem_filter, mem_filter]
      simp +contextual only [uncovered, Set.mem_ofPred_eq, forall_mem_insert,
        Function.update_self, Nat.ModEq, Nat.mod_eq_of_lt hr, hupdate]
      tauto
    rw [hT, prod_insert hm, mul_assoc]
    have hfactor : 0 ≤ 1 - 1 / (m : ℝ) :=
      sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hpos) (Nat.cast_nonneg m))
    exact h.trans (mul_le_mul_of_nonneg_left ha hfactor)

/--
By a simple averaging argument, the moduli in $[m_1, m_2]$ have a choice of residues which forms
an $\varepsilon(m_1, m_2)$-almost covering system, where
$\varepsilon(m_1, m_2) = \prod_{m_1 \leq m \leq m_2} (1 - 1/m)$.
-/
theorem erdos_27.variants.averaging (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) :
    ∃ a : ℕ → ℕ, IsAlmostCovering (∏ m ∈ Finset.Icc m₁ m₂, (1 - 1 / (m : ℝ)))
      (Finset.Icc m₁ m₂) a := by
  let S := Icc m₁ m₂
  have hS (m : ℕ) (hm : m ∈ S) : 0 < m := hm₁.trans (mem_Icc.mp hm).1
  let p := ∏ m ∈ S, m
  have hp : 0 < p := prod_pos hS
  obtain ⟨a, ha⟩ := prefix_bound p S hS
  have hper : Function.Periodic (fun x => x ∈ uncovered S a) p := by
    intro x
    apply propext
    refine forall_congr' fun m => forall_congr' fun hm => ?_
    have hd : m ∣ p := dvd_prod_of_mem (fun k => k) hm
    have he : x + p ≡ x [MOD m] := by
      simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_left x
    exact not_congr ⟨he.symm.trans, he.trans⟩
  refine ⟨a, _, ?_, periodic_density _ hp hper⟩
  rw [Nat.count_eq_card_filter_range, div_le_iff₀ (Nat.cast_pos.mpr hp)]
  exact ha

end Erdos27Averaging

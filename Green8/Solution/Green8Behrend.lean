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

open Finset Real

/-- In an interval six times as long, we can absorb the loss in density
by increasing the constant in the exponent. -/
private lemma rescale (n : ℕ) (hn : 1 ≤ n) :
    ((6 * n : ℕ) : ℝ) * exp (-10 * √(log ((6 * n : ℕ) : ℝ))) ≤ rothNumberNat n := by
  apply le_trans _ Behrend.roth_lower_bound
  push_cast
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₁ : 1 ≤ √(log (6 * n)) := by
    rw [one_le_sqrt, le_log_iff_exp_le (by positivity)]
    linarith [exp_one_lt_d9]
  have h₂ : √(log n) ≤ √(log (6 * n)) :=
    sqrt_le_sqrt (log_le_log (by positivity) (by linarith))
  calc
    _ = (n : ℝ) * (6 * exp (-10 * √(log (6 * n)))) := by ring
    _ ≤ (n : ℝ) * (exp 6 * exp (-10 * √(log (6 * n)))) := by
      gcongr
      linarith [add_one_le_exp 6]
    _ ≤ _ := by
      rw [← exp_add]
      gcongr
      linarith

/-- Each pair {x, 2x} loses at least one element. The separation of the two
intervals makes the choice of a deleted element injective. -/
private lemma deletions {n : ℕ} {S A : Finset ℕ} (hS : S ⊆ Ico (2 * n) (3 * n))
    (hA : ∀ x ∈ S, x ∈ A ∧ x + x ∈ A) : S.card ≤ minDeletions A := by
  have hcard : S.card ≤ A.card := card_le_card fun x hx => (hA x hx).1
  let T := A.powerset.filter (fun B ↦ schurCount B = 0)
  suffices h : T.sup card ≤ A.card - S.card by
    change S.card ≤ A.card - T.sup card
    omega
  apply Finset.sup_le
  intro B hB
  obtain ⟨hBA, hzero⟩ := mem_filter.mp hB
  rw [schurCount, card_eq_zero, filter_eq_empty_iff] at hzero
  have h : S.card ≤ (A \ B).card := by
    apply card_le_card_of_injOn (fun x => if x ∈ B then x + x else x)
    · intro x hx
      obtain ⟨ha, hd⟩ := hA x hx
      simp only [mem_coe, mem_sdiff]
      split
      · next hb => exact ⟨hd, hzero (mem_product.mpr ⟨hb, hb⟩ : (x, x) ∈ B.product B)⟩
      · next hb => exact ⟨ha, hb⟩
    · intro x hx y hy hxy
      have h₁ := mem_Ico.mp (hS hx)
      have h₂ := mem_Ico.mp (hS hy)
      dsimp only at hxy
      split_ifs at hxy <;> omega
  rw [card_sdiff_of_subset (mem_powerset.mp hBA)] at h
  have := card_le_card (mem_powerset.mp hBA)
  omega

/-- For arbitrarily large $N$, a subset with at most $N$ solutions can require at least
$N \exp(-C\sqrt{\log N})$ deletions. Behrend's construction rules out a deletion bound that
decays as any positive power of the solution density [Be46], [Gr05, Section 7]. -/
theorem green_8.variants.behrend_lower :
    ∃ C > (0 : ℝ), ∀ M : ℕ, ∃ N ≥ max M 2, ∃ A ⊆ Finset.Icc 1 N,
      schurCount A ≤ N ∧
        (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (minDeletions A : ℝ) := by
  refine ⟨10, by norm_num, fun M => ?_⟩
  let n := M + 1
  have hn : 1 ≤ n := Nat.succ_pos M
  obtain ⟨S, hS, hcard, hfree⟩ := addRothNumber_spec (Ico (2 * n) (3 * n))
  rw [addRothNumber_Ico, show 3 * n - 2 * n = n by omega] at hcard
  let A := S ∪ S.image (fun x => x + x)
  have bounds : ∀ x ∈ A, 2 * n ≤ x ∧ x < 6 * n := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · have := mem_Ico.mp (hS hx)
      omega
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      have := mem_Ico.mp (hS hy)
      omega
  have small : ∀ x ∈ A, x < 4 * n → x ∈ S := by
    intro x hx h
    rcases mem_union.mp hx with hx | hx
    · exact hx
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      have := mem_Ico.mp (hS hy)
      omega
  refine ⟨6 * n, by unfold n; omega, A, ?_, ?_, ?_⟩
  · intro x hx
    have := bounds x hx
    exact mem_Icc.mpr (by omega)
  · have hcount : schurCount A ≤ S.card := by
      refine le_trans (b := (S.image (fun x => (x, x))).card) (card_le_card ?_) card_image_le
      rintro ⟨x, y⟩ h
      obtain ⟨hxy, hz⟩ := mem_filter.mp h
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      change x + y ∈ A at hz
      have bx := bounds x hx
      have by' := bounds y hy
      have bz := bounds (x + y) hz
      have sx := small x hx (by omega)
      have sy := small y hy (by omega)
      rcases mem_union.mp hz with hz | hz
      · have := mem_Ico.mp (hS hz)
        omega
      obtain ⟨z, sz, he⟩ := mem_image.mp hz
      have eq : x = y := threeAPFree_iff_eq_right.mp hfree sx sz sy he.symm
      exact mem_image.mpr ⟨x, sx, by rw [eq]⟩
    rw [hcard] at hcount
    exact hcount.trans ((rothNumberNat_le n).trans (by omega))
  · apply (rescale n hn).trans
    rw [← hcard]
    exact_mod_cast deletions hS (A := A) fun x hx =>
      ⟨mem_union_left _ hx, mem_union_right _ (mem_image_of_mem _ hx)⟩

end Green8Behrend

/-
Copyright 2025, 2026 The Formal Conjectures Authors.

Adapted from the AP and Green 14 modules for standalone verification.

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

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Bitwise

/-!
# A counterexample to W(3, 29) = 868

There is a colouring of the first 868 positive integers with neither a red
three-term arithmetic progression nor a blue 29-term one. Thus 868 cannot
be the least interval length forcing one of these progressions. This is
the finite counterexample in the sense of Chowdhury, Codel and Heule (2023),
§6.3. We make no claim that the colouring is the one used in their paper.
-/

@[expose] public section

variable {α : Type*} [AddCommMonoid α]

/--
A set $S$ is an arithmetic progression of length $l$ with first term $a$ and difference $d$
if $S = \{a, a + d, ..., a + (l - 1)d\}$, if $l$ is finite, else $S = \{a, a + d, a + 2d, ...\}.
This can be written as `s.IsAPOfLengthWith l a d`, where `l : ℕ∞` may take the infinite
value `⊤`.
-/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/--
The predicate that a set `s` is an arithmetic progression of length `l` (possibly infinite).
This predicate does not assert a specific value for the first term or the difference of the
arithmetic progression.
-/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

open Set

namespace Green14

/--
The set of natural numbers $N$ such that any 2-coloring of ${1, ..., N}$ contains a monochromatic
arithmetic progression of length $k$ (color 0) or length $r$ (color 1).
-/
def mixedMonoAPGuaranteeSet (k r : ℕ) : Set ℕ :=
  { N | ∀ coloring : Icc 1 N → Fin 2,
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, coloring x = 0) ∨
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength r ∧ ∀ x ∈ s, coloring x = 1) }

/--
We define the 2-colour van der Waerden numbers $W(k, r)$ to be the least quantities such that if
$\{1, ... , W(k, r)\}$ is coloured red and blue then there is either a red $k$-term progression
or a blue $r$-term progression.
-/
noncomputable def W (k r : ℕ) : ℕ := sInf (mixedMonoAPGuaranteeSet k r)

/-- The conjectured value 868 is excluded by a single colouring. -/
theorem W_3_29_eq : ¬ W 3 29 = 868 := by
  -- Bit i encodes the colour of i + 1.
  let blue : ℕ :=
    0xff7ffffff7effffffbffdfbfffddffffff7f6ffffffbfffed7ffffbdfdfbfefeffb5fff7e * 2 ^ 576 +
    0xffd3effffb3fff7ffffbf6bffffdeffddfffe6ffffffbff7fffffdffdf6bffffdefeffff * 2 ^ 288 +
    0x7fffdafffbf7fe9f7fffd9fdfbfffefff5ffffff7f6fffffbffff7fffdffffbffffeffff
  let red := (2 ^ 868 - 1) ^^^ blue
  -- Bit i survives k shifts if a progression of length k + 1 starts at i + 1.
  let runs (m d : ℕ) := Nat.rec (motive := fun _ => ℕ) m
    (fun j r => r &&& (m >>> ((j + 1) * d)))
  have avoid (m k : ℕ) (hk : 0 < k) (check : ∀ i < 867 / k, runs m (i + 1) k = 0)
      (s : Finset (Icc 1 868)) (hap : ({(x : ℕ) | x ∈ s}).IsAPOfLength (↑(k + 1 : ℕ)))
      (hc : ∀ x ∈ s, m.testBit (x.val - 1)) : False := by
    obtain ⟨a, d, hcard, heq⟩ := hap
    have mem (j : ℕ) (hj : j ≤ k) : ∃ x ∈ s, x.val = a + j * d := by
      change a + j * d ∈ {(x : ℕ) | x ∈ s}
      rw [heq]
      exact ⟨j, ENat.natCast_lt_natCast.mpr (by omega), by simp⟩
    have hd : d ≠ 0 := by
      rintro rfl
      rw [heq] at hcard
      simp [show ∃ j : ℕ, (j : ℕ∞) < ↑k + 1 from ⟨0, by simp⟩, eq_comm (a := a)] at hcard
      norm_cast at hcard; omega
    obtain ⟨x, _, hx⟩ := mem 0 (by omega)
    obtain ⟨y, _, hy⟩ := mem k le_rfl
    have ha : 1 ≤ a := by simpa [hx] using x.property.1
    have hd' : d ≤ 867 / k := (Nat.le_div_iff_mul_le hk).mpr (by
      rw [mul_comm]; have := y.property.2; omega)
    have bit (j : ℕ) (hj : j ≤ k) : m.testBit (j * d + (a - 1)) := by
      obtain ⟨z, hz, he⟩ := mem j hj
      rw [show j * d + (a - 1) = z.val - 1 by omega, hc z hz]
    have hr (j : ℕ) (hj : j ≤ k) : (runs m d j).testBit (a - 1) := by
      induction j with
      | zero => simpa [runs] using bit 0 hj
      | succ j ih =>
        change (runs m d j &&& (m >>> ((j + 1) * d))).testBit (a - 1) = true
        rw [Nat.testBit_and, Nat.testBit_shiftRight, ih (by omega), bit _ hj]; rfl
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    simpa [check i (by omega)] using hr k le_rfl
  intro h
  have hn : (mixedMonoAPGuaranteeSet 3 29).Nonempty := by
    by_contra! he; simp [W, he] at h
  have hall : 868 ∈ mixedMonoAPGuaranteeSet 3 29 := by rw [← h]; exact Nat.sInf_mem hn
  rcases hall (fun x => if blue.testBit (x.val - 1) then 1 else 0) with ⟨s, hs, hc⟩ | ⟨s, hs, hc⟩
  · refine avoid red 2 (by decide) (by decide +kernel) s hs fun x hx => ?_
    have hlt : x.val - 1 < 868 := by have := x.property.2; omega
    simp only [red, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    simpa [hlt] using hc x hx
  · exact avoid blue 28 (by decide) (by decide +kernel) s hs fun x hx => by simpa using hc x hx

end Green14

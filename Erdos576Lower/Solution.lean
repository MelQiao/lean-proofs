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

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.LinearCombination

/-!
# The lower bound in Erdős problem 576

Adapted from google-deepmind/formal-conjectures at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63.
The graph and statement come from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean`
and `FormalConjectures/ErdosProblems/576.lean`, respectively.

* [Erdős problem 576](https://www.erdosproblems.com/576)
* [ErSi70] Erdős, P. and Simonovits, M., *Some extremal problems in graph theory*.
  Combinatorial theory and its applications, I-III (1970), 377-390.
-/

@[expose] public section

namespace Erdos576Lower

open Filter SimpleGraph
open scoped Finset

/-- `hypercube n` is the `n`-dimensional hypercube graph `Qₙ`: the vertices are the `n`-bit
vectors, and two vertices are adjacent when they differ in exactly one coordinate. -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := #{i | u i ≠ v i} = 1
  symm.symm _ _ h := by
    refine Eq.trans ?_ h
    exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ ne_comm)
  loopless.irrefl _ := by simp

private instance (n : ℕ) : DecidableRel (hypercube n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (#{i | u i ≠ v i} = 1))

/-- The affine polarity graph, with loops removed. -/
private def polarity (p : ℕ) : SimpleGraph (ZMod p × ZMod p) where
  Adj x y := x ≠ y ∧ x.2 + y.2 = x.1 * y.1
  symm.symm x y h := ⟨h.1.symm, by rw [add_comm, h.2, mul_comm]⟩
  loopless.irrefl _ h := h.1 rfl

private instance (p : ℕ) : DecidableRel (polarity p).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ x.2 + y.2 = x.1 * y.1))

variable {p : ℕ} [Fact p.Prime]

/-- Two distinct vertices have at most one common neighbor. -/
private lemma common_neighbor_unique {a b c d : ZMod p × ZMod p} (hab : a ≠ b)
    (hac : (polarity p).Adj a c) (hbc : (polarity p).Adj b c)
    (had : (polarity p).Adj a d) (hbd : (polarity p).Adj b d) : c = d := by
  have ha : a.1 ≠ b.1 := by
    intro h
    apply hab
    refine Prod.ext h (add_right_cancel (b := c.2) ?_)
    rw [hac.2, hbc.2, h]
  have hz : (a.1 - b.1) * (c.1 - d.1) = 0 := by
    linear_combination -hac.2 + hbc.2 + had.2 - hbd.2
  have hc := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ha))
  refine Prod.ext hc (add_left_cancel (a := a.2) ?_)
  rw [hac.2, had.2, hc]

/-- A square face of a cube would give two different common neighbors.
Mapping into a larger vertex set just adds isolated vertices. -/
private lemma cube_free {n : ℕ} (e : ZMod p × ZMod p ↪ Fin n) :
    (hypercube 3).Free ((polarity p).map e) := by
  rintro ⟨f⟩
  let u := ![false, false, false]
  let v := ![true, true, false]
  let w := ![true, false, false]
  let z := ![false, true, false]
  obtain ⟨a, c, hac, ha, hc⟩ := (map_adj e (polarity p) _ _).mp
    (f.toHom.map_adj (show (hypercube 3).Adj u w by decide))
  obtain ⟨b, d, hbd, hb, hd⟩ := (map_adj e (polarity p) _ _).mp
    (f.toHom.map_adj (show (hypercube 3).Adj v z by decide))
  have hbc : (polarity p).Adj b c := by
    rw [← map_adj_apply (f := e), hb, hc]
    exact f.toHom.map_adj (by decide)
  have had : (polarity p).Adj a d := by
    rw [← map_adj_apply (f := e), ha, hd]
    exact f.toHom.map_adj (by decide)
  have hab : a ≠ b := by
    intro h
    have huv : u ≠ v := ne_of_apply_ne (fun x ↦ x 0) (by decide)
    exact huv (f.injective (ha.symm.trans ((congrArg e h).trans hb)))
  have hcd := common_neighbor_unique hab hac hbc had hbd
  have hwz : w ≠ z := ne_of_apply_ne (fun x ↦ x 0) (by decide)
  exact hwz (f.injective (hc.symm.trans ((congrArg e hcd).trans hd)))

/-- Each first coordinate different from the given one supplies a neighbor. -/
private lemma degree_lower (x : ZMod p × ZMod p) : p - 1 ≤ (polarity p).degree x := by
  calc
    p - 1 = #((Finset.univ : Finset (ZMod p)).erase x.1) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    _ ≤ #((polarity p).neighborFinset x) := by
      refine Finset.card_le_card_of_injOn (fun t ↦ (t, x.1 * t - x.2)) ?_ ?_
      · intro t ht
        rw [Finset.mem_coe, mem_neighborFinset]
        exact ⟨fun h ↦ (Finset.mem_erase.mp ht).1 (congrArg Prod.fst h.symm),
          add_sub_cancel _ _⟩
      · exact fun _ _ _ _ h ↦ congrArg Prod.fst h
    _ = _ := card_neighborFinset_eq_degree _ _

/-- The finite bound after padding the graph on `p²` vertices to `n` vertices. -/
private lemma finite_lower {n : ℕ} (hn : p ^ 2 ≤ n) :
    p ^ 2 * (p - 1) ≤ 2 * extremalNumber n (hypercube 3) := by
  have hcard : Fintype.card (ZMod p × ZMod p) = p ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, pow_two]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (ZMod p × ZMod p) ≤ Fintype.card (Fin n) by
      rwa [hcard, Fintype.card_fin])
  have he := card_edgeFinset_le_extremalNumber (cube_free e)
  rw [card_edgeFinset_map, Fintype.card_fin] at he
  calc
    p ^ 2 * (p - 1) = ∑ _ : ZMod p × ZMod p, (p - 1) := by simp [hcard]
    _ ≤ ∑ x, (polarity p).degree x := Finset.sum_le_sum fun x _ ↦ degree_lower x
    _ = _ := sum_degrees_eq_twice_card_edges _
    _ ≤ _ := Nat.mul_le_mul_left _ he

/--
Erdős and Simonovits [ErSi70] proved that
$(1/2+o(1))n^{3/2}\leq\mathrm{ex}(n;Q_3)$.
-/
theorem erdos_576.variants.lower_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 / 2 - ε) * (n : ℝ) ^ (3 / 2 : ℝ) ≤
        (extremalNumber n (hypercube 3) : ℝ) := by
  intro ε hε
  let δ := min (ε / 3) (1 / 2)
  have hδ : 0 < δ := by
    unfold δ
    positivity
  have hδε : δ ≤ ε / 3 := min_le_left _ _
  have hδ' : δ ≤ 1 / 2 := min_le_right _ _
  have hs : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  -- Allow for the prime gap and the loss of one neighbor per vertex.
  filter_upwards [hs.eventually (Nat.eventually_exists_prime_mem_Ioc_sub hδ),
    (hs.const_mul_atTop hδ).eventually (eventually_ge_atTop 1)] with n hn hlarge
  obtain ⟨p, hp, hlow, hupp⟩ := hn
  have : Fact p.Prime := ⟨hp⟩
  have hpn : p ^ 2 ≤ n := by
    have h := pow_le_pow_left₀ (by positivity) hupp 2
    rw [Real.sq_sqrt (by positivity)] at h
    exact_mod_cast h
  have hedge := Nat.cast_le (α := ℝ) |>.mpr (finite_lower hpn)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one, Nat.cast_mul,
    Nat.cast_ofNat] at hedge
  have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt n ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hcoeff : 1 - 2 * ε ≤ (1 - 2 * δ) ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg δ) (show 0 ≤ 3 - 2 * δ by linarith)]
  have hnonneg : 0 ≤ (1 - 2 * δ) * Real.sqrt n :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hbound : (1 - 2 * δ) * Real.sqrt n ≤ p - (1 : ℝ) := by linarith
  suffices (1 - 2 * ε) * (n : ℝ) ^ (3 / 2 : ℝ) ≤
      2 * (extremalNumber n (hypercube 3) : ℝ) by linarith
  rw [hpow]
  calc
    _ ≤ (1 - 2 * δ) ^ 3 * Real.sqrt n ^ 3 :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = ((1 - 2 * δ) * Real.sqrt n) ^ 3 := (mul_pow _ _ _).symm
    _ ≤ (p : ℝ) ^ 2 * (p - 1 : ℝ) := by
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ hnonneg (by linarith) 2) hbound hnonneg
        (sq_nonneg _)
    _ ≤ _ := hedge

end Erdos576Lower

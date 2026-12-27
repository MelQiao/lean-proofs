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

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Pi

/-!
# Erdős 593, the odd-cycle graph variant

The statement and definition of the chromatic cardinal are adapted from
google-deepmind/formal-conjectures at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63,
FormalConjectures/ErdosProblems/593.lean and
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean.

The graph result is attributed there to Erdős, Galvin and Hajnal (1975).
-/

@[expose] public section

open Cardinal SimpleGraph

namespace Erdos593Odd

universe u

/-- The infimum of the cardinalities of all palettes admitting a proper coloring. -/
noncomputable def chromaticCardinal {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : #C = κ), Nonempty (G.Coloring C)}

/-- A shift of increasing words of length `n + 1`. Only coordinates `0, …, n`
matter. The comparison also orients the edges for words of length one. -/
private def Shift {A : Type u} (n : ℕ) (x y : ℕ → A) : Prop :=
  WellOrderingRel (x 0) (y 0) ∧ ∀ i < n, x (i + 1) = y i

/-- For any prescribed palette, build increasing words for which every coloring
leaves a monochromatic shift. At the inductive step the new vertices are the
old shifts. Color each old vertex by the set of colors of its outgoing shifts. -/
private theorem large_shift (n : ℕ) (C : Type u) :
    ∃ (A V : Type u) (x : V → ℕ → A),
      (∀ v i j, i < j → j ≤ n → WellOrderingRel (x v i) (x v j)) ∧
      ∀ c : V → C, ∃ v w, Shift n (x v) (x w) ∧ c v = c w := by
  induction n generalizing C with
  | zero =>
    refine ⟨Set C, Set C, fun v _ => v, by intros; omega, ?_⟩
    intro c
    by_contra h
    apply Function.cantor_injective c
    intro v w hvw
    rcases trichotomous_of WellOrderingRel v w with hlt | heq | hgt
    · exact (h ⟨v, w, ⟨hlt, by intros; omega⟩, hvw⟩).elim
    · exact heq
    · exact (h ⟨w, v, ⟨hgt, by intros; omega⟩, hvw.symm⟩).elim
  | succ n ih =>
    obtain ⟨A, V, x, hx, hc⟩ := ih (Set C)
    let E := {e : V × V // Shift n (x e.1) (x e.2)}
    let y (e : E) (i : ℕ) := Nat.casesOn (motive := fun _ => A) i (x e.val.1 0) (x e.val.2)
    refine ⟨A, E, y, ?_, ?_⟩
    · intro e i j hij hj
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero =>
          cases j with
          | zero => exact e.property.1
          | succ j =>
            exact _root_.trans e.property.1 (hx e.val.2 0 (j + 1) (by omega) (by omega))
        | succ i => exact hx e.val.2 i j (by omega) (by omega)
    · intro c
      let out (v : V) : Set C := {a | ∃ e : E, e.val.1 = v ∧ c e = a}
      obtain ⟨v, w, hvw, heq⟩ := hc out
      let e : E := ⟨(v, w), hvw⟩
      have hmem : c e ∈ out w := heq ▸ (show c e ∈ out v from ⟨e, rfl, rfl⟩)
      obtain ⟨f, hf, hcol⟩ := hmem
      refine ⟨e, f, ⟨?_, ?_⟩, hcol.symm⟩
      · change WellOrderingRel (x v 0) (x f.val.1 0)
        rw [hf]
        exact hvw.1
      · intro i hi
        change x w i = y f i
        rw [← hf]
        cases i with
        | zero => rfl
        | succ i => exact f.property.2 i (by omega)

/-- Product with the complete graph on the desired palette. -/
private def host (U : Type u) {A V : Type u} (n : ℕ) (x : V → ℕ → A) :
    SimpleGraph (V × U) :=
  fromRel fun v w => Shift n (x v.1) (x w.1) ∧ v.2 ≠ w.2

/-- In a coloring with fewer than `#U` colors, two consecutive words have
identically colored fibers. Every two distinct positions in these fibers are
joined across them, forcing that common coloring to be injective. -/
private theorem chromatic_host (U : Type u) {A V : Type u} (n : ℕ) (x : V → ℕ → A)
    (hc : ∀ c : V → U → U, ∃ v w, Shift n (x v) (x w) ∧ c v = c w) :
    chromaticCardinal (host U n x) = #U := by
  have hcol : Nonempty ((host U n x).Coloring U) := by
    refine ⟨Coloring.mk Prod.snd ?_⟩
    intro v w h
    rcases h.2 with h | h
    · exact h.2
    · exact h.2.symm
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _) ⟨U, rfl, hcol⟩
  · refine le_csInf ⟨#U, U, rfl, hcol⟩ ?_
    rintro _ ⟨C, rfl, ⟨c⟩⟩
    by_contra! h
    obtain ⟨e⟩ := (Cardinal.le_def C U).mp h.le
    obtain ⟨v, w, hvw, heq⟩ := hc (fun v i => e (c (v, i)))
    apply h.not_ge
    apply Cardinal.mk_le_of_injective (f := fun i => c (v, i))
    intro i j hij
    by_contra hne
    have hadj : (host U n x).Adj (v, i) (w, j) :=
      ⟨fun h => hne (congrArg Prod.snd h), Or.inl ⟨hvw, hne⟩⟩
    exact c.valid hadj (hij.trans (e.injective (congrFun heq j)))

open scoped Fin.CommRing in
/-- Follow the middle letter of the initial word. Its position changes by one
at each step, so in `k` steps it stays inside a word of length `2 * k + 1`.
After an odd number of steps it cannot occupy its original position. -/
private theorem exclude_cycle {U A V : Type u} (k : ℕ) (hodd : Odd k) (hk : 3 ≤ k)
    (x : V → ℕ → A) (hx : ∀ v i j, i < j → j ≤ 2 * k → WellOrderingRel (x v i) (x v j)) :
    IsEmpty (cycleGraph k →g host U (2 * k) x) := by
  let _ : NeZero k := ⟨by omega⟩
  constructor
  intro f
  let v (t : ℕ) := (f (t : Fin k)).1
  have track (t : ℕ) (ht : t ≤ k) :
      ∃ j : ℕ, k ≤ j + t ∧ j ≤ k + t ∧ (j + t) % 2 = k % 2 ∧ x (v t) j = x (v 0) k := by
    induction t with
    | zero => exact ⟨k, by omega, by omega, rfl, rfl⟩
    | succ t ih =>
      obtain ⟨j, hj, hj', hp, heq⟩ := ih (by omega)
      have hadj : (cycleGraph k).Adj (t : Fin k) ((t + 1 : ℕ) : Fin k) := by
        apply cycleGraph_adj'.mpr
        right
        rw [Nat.cast_succ, add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      rcases (f.map_adj hadj).2 with h | h
      · have hstep : x (v t) (j - 1 + 1) = x (v (t + 1)) (j - 1) :=
          h.1.2 (j - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at hstep
        exact ⟨j - 1, by omega, by omega, by omega, hstep.symm.trans heq⟩
      · have hstep : x (v (t + 1)) (j + 1) = x (v t) j := h.1.2 j (by omega)
        exact ⟨j + 1, by omega, by omega, by omega, hstep.trans heq⟩
  obtain ⟨j, _, hj, hp, heq⟩ := track k le_rfl
  have hv : v k = v 0 := by simp [v]
  rw [hv] at heq
  have hkodd := Nat.odd_iff.mp hodd
  rcases lt_or_gt_of_ne (show j ≠ k by omega) with h | h
  · have hlt := hx (v 0) j k h (by omega)
    rw [heq] at hlt
    exact irrefl _ hlt
  · have hlt := hx (v 0) k j h (by omega)
    rw [heq] at hlt
    exact irrefl _ hlt

/-- For any odd `k ≥ 3` some graph of chromatic cardinal precisely ℵ₁ admits
no homomorphism from the cycle of length `k`. -/
theorem erdos_593.variants.graph_case_no_odd_cycle :
    ∀ k : ℕ, Odd k → 3 ≤ k →
      ∃ (V : Type u) (G : SimpleGraph V),
        chromaticCardinal G = ℵ_ 1 ∧
        IsEmpty (cycleGraph k →g G) := by
  intro k hodd hk
  let U := (ℵ_ 1 : Cardinal.{u}).out
  obtain ⟨A, V, x, hx, hc⟩ := large_shift (2 * k) (U → U)
  refine ⟨V × U, host U (2 * k) x, ?_, exclude_cycle k hodd hk x hx⟩
  exact (chromatic_host U _ x hc).trans (Cardinal.mk_out _)

end Erdos593Odd

end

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

end

/-!
# The Davenport constant of a product of two cyclic groups

Definitions and statement adapted from google-deepmind/formal-conjectures,
`FormalConjectures/Paper/DavenportConstantRankThree.lean`, revision
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`.

J. E. Olson, *A combinatorial problem on finite Abelian groups, II*,
J. Number Theory 1 (1969), 195–199.
[doi:10.1016/0022-314X(69)90037-7](https://doi.org/10.1016/0022-314X(69)90037-7)

The upper bound follows by induction on the first modulus. For a prime divisor `p` of
both moduli, Chevalley–Warning yields disjoint blocks whose sums vanish modulo `p`.
Apply the induction hypothesis to the block sums divided by `p`. The polynomial argument
uses the same support construction as Mathlib's Erdős–Ginzburg–Ziv proof.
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

open Finset MvPolynomial

variable {ι : Type*} {s : Finset ι} {p : ℕ}

/-- Pad by fewer than `n` zeroes so that an Erdős–Ginzburg–Ziv set must meet `s`. -/
private lemma cyclic {n : ℕ} (hn : 1 ≤ n) (a : ι → ℤ) (hs : n ≤ #s) :
    ∃ t ⊆ s, t.Nonempty ∧ (n : ℤ) ∣ ∑ i ∈ t, a i := by
  obtain ⟨t, ht, hc, hd⟩ := Int.erdos_ginzburg_ziv
    (s := s.disjSum (range (n - 1))) (n := n) (Sum.elim a (fun _ => 0))
    (by rw [card_disjSum, card_range]; omega)
  obtain ⟨hl, hr⟩ := subset_disjSum.mp ht
  refine ⟨t.toLeft, hl, card_pos.mp ?_, ?_⟩
  · have h := card_le_card hr
    rw [card_range] at h
    rw [← card_toLeft_add_card_toRight] at hc
    omega
  · rw [sum_sum_eq_sum_toLeft_add_sum_toRight] at hd
    simpa using hd

section Prime

variable [Fact p.Prime]

/-- Each congruence costs `p - 1` degrees. A nontrivial common root selects the indices
where the corresponding variable is nonzero. -/
private lemma prime_selection {δ : Type} [Fintype δ] (a : δ → ι → ℤ)
    (hs : Fintype.card δ * (p - 1) < #s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ j, (p : ℤ) ∣ ∑ i ∈ t, a j i := by
  classical
  let f (j : δ) : MvPolynomial s (ZMod p) :=
    ∑ i : s, (a j i : ZMod p) • X i ^ (p - 1)
  have hdeg : ∑ j, (f j).totalDegree < Fintype.card s := by
    calc
      _ ≤ ∑ _ : δ, (p - 1) := by
        refine sum_le_sum fun j _ => totalDegree_finsetSum_le fun i _ => ?_
        exact (totalDegree_smul_le ..).trans (totalDegree_X_pow ..).le
      _ < _ := by simpa using hs
  have hp := (Fact.out : p.Prime).one_lt
  let z : {x : s → ZMod p // ∀ j, eval x (f j) = 0} :=
    ⟨0, by simp [f, hp, tsub_eq_zero_iff_le]⟩
  have hdiv := char_dvd_card_solutions_of_fintype_sum_lt p hdeg
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card
    (hp.trans_le (Nat.le_of_dvd (@Fintype.card_pos _ _ ⟨z⟩) hdiv)) z
  refine ⟨({i : s | x.val i ≠ 0} : Finset _).map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · simp +contextual [subset_iff]
  · rw [← Subtype.coe_ne_coe, Function.ne_iff] at hx
    obtain ⟨i, hi⟩ := hx
    exact ⟨i.val, mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩⟩
  · intro j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, sum_map, Int.cast_sum]
    simpa [f, ZMod.pow_card_sub_one, sum_filter] using x.property j

/-- The prime two-dimensional bound. -/
private lemma prime_pair (a b : ι → ℤ) (hs : 2 * p - 1 ≤ #s) :
    ∃ t ⊆ s, t.Nonempty ∧ (p : ℤ) ∣ ∑ i ∈ t, a i ∧ (p : ℤ) ∣ ∑ i ∈ t, b i := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨t, ht, hn, hd⟩ := prime_selection (s := s) (p := p) (δ := Fin 2)
    (fun j => if j = 0 then a else b) (by rw [Fintype.card_fin]; omega)
  exact ⟨t, ht, hn, hd 0, hd 1⟩

/-- Add a congruence for the size of the chosen set. If it has size `2p`, split it into
two nonempty zero-sum sets and take a smaller one. -/
private lemma short_pair (a b : ι → ℤ) (hs : 3 * p - 2 ≤ #s) :
    ∃ t ⊆ s, t.Nonempty ∧ #t ≤ p ∧
      (p : ℤ) ∣ ∑ i ∈ t, a i ∧ (p : ℤ) ∣ ∑ i ∈ t, b i := by
  classical
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨s', hsub, hc⟩ := exists_subset_card_eq hs
  obtain ⟨t, ht, hn, hd⟩ := prime_selection (s := s') (p := p) (δ := Fin 3)
    (fun j => if j = 0 then a else if j = 1 then b else fun _ => 1)
    (by rw [Fintype.card_fin]; omega)
  have ha : (p : ℤ) ∣ ∑ i ∈ t, a i := hd 0
  have hb : (p : ℤ) ∣ ∑ i ∈ t, b i := hd 1
  have hsize : (p : ℤ) ∣ ∑ _i ∈ t, (1 : ℤ) := hd 2
  have hdiv : p ∣ #t := by simpa [Int.natCast_dvd_natCast] using hsize
  by_cases hsmall : #t ≤ p
  · exact ⟨t, ht.trans hsub, hn, hsmall, ha, hb⟩
  have hbound := card_le_card ht
  have htwo : #t - p = p := Nat.eq_of_dvd_of_lt_two_mul (by omega)
    (Nat.dvd_sub hdiv (dvd_refl p)) (by omega)
  obtain ⟨v, hv, hvc⟩ := exists_subset_card_eq (show 2 * p - 1 ≤ #t by omega)
  obtain ⟨u, hu, hun, hua, hub⟩ := prime_pair a b hvc.ge
  have hut := hu.trans hv
  by_cases hshort : #u ≤ p
  · exact ⟨u, hut.trans (ht.trans hsub), hun, hshort, hua, hub⟩
  have huc := card_le_card hu
  refine ⟨t \ u, sdiff_subset.trans (ht.trans hsub),
    sdiff_nonempty_of_card_lt_card (by omega), ?_, ?_, ?_⟩
  · rw [card_sdiff_of_subset hut]
    omega
  · rw [sum_sdiff_eq_sub hut]
    exact dvd_sub ha hua
  · rw [sum_sdiff_eq_sub hut]
    exact dvd_sub hb hub

/-- Remove short zero-sum blocks until only the last block remains to be found. For that
last step, the weaker bound `2p - 1` suffices. -/
private lemma blocks (a b : ι → ℤ) (k : ℕ) (hs : (k + 2) * p - 1 ≤ #s) :
    ∃ A : Finset (Finset ι), #A = k + 1 ∧ (A : Set (Finset ι)).Pairwise Disjoint ∧
      ∀ t ∈ A, t ⊆ s ∧ t.Nonempty ∧
        (p : ℤ) ∣ ∑ i ∈ t, a i ∧ (p : ℤ) ∣ ∑ i ∈ t, b i := by
  classical
  induction k generalizing s with
  | zero =>
    obtain ⟨t, ht, hn, ha, hb⟩ := prime_pair a b hs
    exact ⟨{t}, by simp, by simp, by simpa using And.intro ht ⟨hn, ha, hb⟩⟩
  | succ k ih =>
    have h := Nat.mul_le_mul_right p (show 3 ≤ k + 1 + 2 by omega)
    obtain ⟨t, ht, hn, hc, ha, hb⟩ := short_pair (p := p) (s := s) a b (by omega)
    have hrem : (k + 2) * p - 1 ≤ #(s \ t) := by
      rw [card_sdiff_of_subset ht]
      rw [Nat.succ_mul] at hs
      omega
    obtain ⟨A, hA, hd, hmem⟩ := ih hrem
    have hdisj (u) (hu : u ∈ A) : Disjoint t u :=
      disjoint_sdiff.mono_right (hmem u hu).1
    have hnew : t ∉ A := by
      intro hta
      obtain ⟨i, hi⟩ := hn
      exact disjoint_left.mp (hdisj t hta) hi hi
    refine ⟨insert t A, by rw [card_insert_of_notMem hnew, hA], ?_, ?_⟩
    · rw [coe_insert, Set.pairwise_insert_of_symm]
      exact ⟨hd, fun u hu _ => hdisj u hu⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨ht, hn, ha, hb⟩
      · exact ⟨(hmem u hu).1.trans sdiff_subset, (hmem u hu).2⟩

end Prime

/-- The sum on a union of disjoint blocks is `p` times the sum of the block quotients. -/
private lemma lift_blocks [DecidableEq ι] {A : Finset (Finset ι)}
    (hd : (A : Set (Finset ι)).Pairwise Disjoint) (a : ι → ℤ) {m : ℕ}
    (ha : ∀ t ∈ A, (p : ℤ) ∣ ∑ i ∈ t, a i)
    (hq : (m : ℤ) ∣ ∑ t ∈ A, (∑ i ∈ t, a i) / p) :
    ((p * m : ℕ) : ℤ) ∣ ∑ i ∈ A.biUnion id, a i := by
  simp only [sum_biUnion (t := id) hd, id_eq, Int.natCast_mul]
  rw [← Int.dvd_div_iff_mul_dvd (dvd_sum ha), Int.sum_div ha]
  exact hq

/-- Use integer lifts so that every block sum vanishing modulo `p` can be divided by `p`.
The resulting pairs have smaller moduli `m / p` and `n / p`. -/
private lemma select_pairs (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ∣ n)
    (a b : ι → ℤ) (hs : m + n - 1 ≤ #s) :
    ∃ t ⊆ s, t.Nonempty ∧ (m : ℤ) ∣ ∑ i ∈ t, a i ∧ (n : ℤ) ∣ ∑ i ∈ t, b i := by
  classical
  induction m using Nat.strong_induction_on generalizing n ι with
  | ind m ih =>
    by_cases h : m = 1
    · subst m
      obtain ⟨t, ht, hne, hb⟩ := cyclic hn b (s := s) (by omega)
      exact ⟨t, ht, hne, by simp, hb⟩
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd h
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨v, rfl⟩ := hpm.trans hmn
    obtain ⟨u, rfl⟩ := hpm
    have hu : 1 ≤ u := Nat.pos_of_mul_pos_left hm
    have hv : 1 ≤ v := Nat.pos_of_mul_pos_left hn
    have huv := Nat.dvd_of_mul_dvd_mul_left hp.pos hmn
    have hs' : (u + v - 2 + 2) * p - 1 ≤ #s := by
      rw [Nat.sub_add_cancel (by omega), mul_comm, mul_add]
      exact hs
    obtain ⟨A, hc, hd, hmem⟩ := blocks a b _ hs'
    obtain ⟨B, hB, hne, ha, hb⟩ := ih u (lt_mul_of_one_lt_left hu hp.one_lt) v hu hv huv
      (s := A) (fun t => (∑ i ∈ t, a i) / p) (fun t => (∑ i ∈ t, b i) / p) (by omega)
    refine ⟨B.biUnion id, biUnion_subset.mpr fun t ht => (hmem t (hB ht)).1, ?_, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hne
      exact biUnion_nonempty.mpr ⟨t, ht, (hmem t (hB ht)).2.1⟩
    · exact lift_blocks (hd.mono hB) a (fun t ht => (hmem t (hB ht)).2.2.1) ha
    · exact lift_blocks (hd.mono hB) b (fun t ht => (hmem t (hB ht)).2.2.2) hb

/-- Distinguish repeated terms by their occurrence numbers. Taking a submultiset and
recovering a sublist preserves both nonemptiness and the sum. -/
private lemma upper_bound {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ∣ n)
    (l : List (ZMod m × ZMod n)) (hl : m + n - 1 ≤ l.length) :
    HasNonemptyZeroSumSublist l := by
  classical
  obtain ⟨t, ht, hne, ha, hb⟩ := select_pairs m n hm hn hmn
    (s := (l : Multiset (ZMod m × ZMod n)).toEnumFinset)
    (fun i => i.1.1.cast) (fun i => i.1.2.cast) (by simpa using hl)
  have hle := Multiset.map_fst_le_of_subset_toEnumFinset ht
  rw [← Multiset.coe_toList (t.val.map Prod.fst)] at hle
  obtain ⟨u, hu, hsub⟩ := Multiset.coe_le.mp hle
  have heq := (Multiset.coe_eq_coe.mpr hu).trans (Multiset.coe_toList _)
  refine ⟨u, hsub, ?_, ?_⟩
  · have hcard := congrArg Multiset.card heq
    simp only [Multiset.coe_card, Multiset.card_map, card_val] at hcard
    exact List.length_pos_iff_ne_nil.mp (hcard.symm ▸ card_pos.mpr hne)
  · rw [← Multiset.sum_coe, heq, ← sum_eq_multiset_sum]
    apply Prod.ext
    · rw [Prod.fst_sum]
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha
    · rw [Prod.snd_sum]
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb

/-- Each coordinate counts the number of selected copies of one of the generators.
The available counts are strictly smaller than the respective moduli. -/
private lemma lower_bound {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ HasNonemptyZeroSumSublist
      (List.replicate (m - 1) (1, 0) ++ List.replicate (n - 1) (0, 1) :
        List (ZMod m × ZMod n)) := by
  rintro ⟨t, ht, hne, hsum⟩
  obtain ⟨u, v, rfl, hu, hv⟩ := List.sublist_append_iff.mp ht
  obtain ⟨i, hi, rfl⟩ := List.sublist_replicate_iff.mp hu
  obtain ⟨j, hj, rfl⟩ := List.sublist_replicate_iff.mp hv
  rw [List.sum_append, List.sum_replicate, List.sum_replicate] at hsum
  have hmi : m ∣ i := (ZMod.natCast_eq_zero_iff i m).mp (by
    simpa [Prod.smul_mk, nsmul_eq_mul] using congrArg Prod.fst hsum)
  have hnj : n ∣ j := (ZMod.natCast_eq_zero_iff j n).mp (by
    simpa [Prod.smul_mk, nsmul_eq_mul] using congrArg Prod.snd hsum)
  apply hne
  rw [Nat.eq_zero_of_dvd_of_lt hmi (by omega), Nat.eq_zero_of_dvd_of_lt hnj (by omega)]
  rfl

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
  have h := upper_bound hn₁ hn₂ h12
  rw [davenportConstant]
  refine le_antisymm (Nat.sInf_le h) (le_csInf ⟨_, h⟩ fun d hd => ?_)
  by_contra! hlt
  exact lower_bound hn₁ hn₂ (hd _ (by simp; omega))

end DavenportRankTwo

end

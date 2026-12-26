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

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.Order.SymmDiff

/-!
# Uniform obstruction for Green's problem 90

Definitions and statement adapted from Formal Conjectures, GreensOpenProblems/90.lean
at 685248b9d6c7d694d8f07fa39723ebd7d4c32768.
The mathematical result is due to Jie Ma, Quanyu Tang and Max Wenqiang Xu,
[Almost Affine Invariance Over Prime Fields](https://arxiv.org/abs/2605.13454),
Proposition 2.1.

We work directly with unnormalised Fourier mass, retaining the zero frequency until
`exponent_bound`. Translation errors bound the mass of frequencies where multiplication
by a small prime wraps around. To quantify the valuation argument, we test the change
of Fourier mass against the truncated exponent `min (valuation q r) T`. Summing over
primes yields `T * θ(N) ≤ 16 * log p` under an explicit small-error hypothesis.
-/

@[expose] public section

open Filter
open scoped symmDiff

namespace Green90Obstruction

/-- The image of $A$ under $x \mapsto ax+b$ in $\mathbb Z/p\mathbb Z$. -/
def affineImage {p : ℕ} (A : Finset (ZMod p)) (a b : ZMod p) : Finset (ZMod p) :=
  A.image fun x ↦ a * x + b

/-- The maximum of $|A \mathbin{\triangle} (aA+b)|$ over integer coefficients
$1 \le |a| \le K$, $|b| \le K$ with $p \nmid a$. The empty maximum is zero. -/
def maxAffineError {p : ℕ} (A : Finset (ZMod p)) (K : ℕ) : ℕ :=
  let box := (Finset.range (2 * K + 1)).image fun (i : ℕ) ↦ (i : ℤ) - K
  (box.filter fun a ↦ ¬ (p : ℤ) ∣ a).sup fun a ↦
    box.sup fun b ↦ (A ∆ affineImage A a b).card

/-- The filter in which the prime modulus tends to infinity. -/
def primesAtTop : Filter Nat.Primes := comap ((↑) : Nat.Primes → ℕ) atTop

open Finset ZMod
open scoped Real ComplexConjugate

noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- Unnormalised Fourier coefficients, with the positive sign convention. -/
def coeff (A : Finset (ZMod p)) (r : ZMod p) : ℂ :=
  ∑ x ∈ A, stdAddChar (x * r)

lemma orthogonal (x y : ZMod p) :
    ∑ r, stdAddChar (x * r) * conj (stdAddChar (y * r)) =
      if x = y then (p : ℂ) else 0 := by
  simp only [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← neg_mul, ← add_mul]
  split_ifs with h
  · simp [h, AddChar.map_zero_eq_one, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one
      (isPrimitive_stdAddChar p (show x + -y ≠ 0 by simpa [sub_eq_add_neg] using sub_ne_zero.mpr h))

lemma pairing (A B : Finset (ZMod p)) :
    ∑ r, coeff A r * conj (coeff B r) = (p : ℂ) * (A ∩ B).card := by
  simp only [coeff, map_sum, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ x : ZMod p, (∑ r, ∑ y ∈ B, stdAddChar (x * r) * conj (stdAddChar (y * r))) =
      ∑ y ∈ B, if x = y then (p : ℂ) else 0 from fun x ↦ by rw [sum_comm]; simp_rw [orthogonal]]
  simp [mul_comm]

lemma parseval (A : Finset (ZMod p)) :
    ∑ r, ‖coeff A r‖ ^ 2 = (p : ℝ) * A.card := by
  apply Complex.ofReal_injective
  simpa [Complex.mul_conj, Complex.normSq_eq_norm_sq] using pairing A A

lemma parseval_sub (A B : Finset (ZMod p)) :
    ∑ r, ‖coeff A r - coeff B r‖ ^ 2 = (p : ℝ) * (A ∆ B).card := by
  have h : (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
    rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
    have h₁ := card_sdiff_add_card_inter A B
    have h₂ := card_sdiff_add_card_inter B A
    rw [inter_comm] at h₂
    omega
  have h' : ((A ∆ B).card : ℂ) + 2 * (A ∩ B).card = A.card + (B.card : ℂ) := by
    exact_mod_cast h
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    map_sub, sub_mul, mul_sub, sum_sub_distrib, pairing, inter_self, inter_comm B A]
  push_cast
  linear_combination - (p : ℂ) * h'

lemma coeff_affine (A : Finset (ZMod p)) (a b r : ZMod p) (ha : a ≠ 0) :
    coeff (affineImage A a b) r = stdAddChar (b * r) * coeff A (a * r) := by
  unfold coeff affineImage
  rw [sum_image, mul_sum]
  · refine sum_congr rfl fun x _ ↦ ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  · exact fun x _ y _ h ↦ mul_left_cancel₀ ha (add_right_cancel h)

lemma affine_bound (A : Finset (ZMod p)) {K a b : ℕ} (ha : a ≤ K) (hb : b ≤ K)
    (h : (a : ZMod p) ≠ 0) :
    ∑ r, ‖coeff A r - stdAddChar ((b : ZMod p) * r) * coeff A (a * r)‖ ^ 2 ≤
      (p : ℝ) * maxAffineError A K := by
  simp_rw [← coeff_affine A a b _ h, parseval_sub]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  norm_cast
  have mem (x : ℕ) (hx : x ≤ K) :
      (x : ℤ) ∈ (range (2 * K + 1)).image fun i : ℕ ↦ (i : ℤ) - K :=
    mem_image.mpr ⟨x + K, mem_range.mpr (by omega), by omega⟩
  have hd : ¬ (p : ℤ) ∣ (a : ℤ) := by
    intro hd
    exact h ((ZMod.natCast_eq_zero_iff a p).mpr (by exact_mod_cast hd))
  unfold maxAffineError
  dsimp
  apply le_trans _ (le_sup (f := _) (mem_filter.mpr ⟨mem a ha, hd⟩))
  simpa using le_sup (f := fun z : ℤ ↦ (A ∆ affineImage A (a : ℤ) z).card) (mem b hb)

lemma norm_char (r : ZMod p) : ‖stdAddChar r‖ = 1 := Circle.norm_coe _

lemma chord (r : ZMod p) :
    4 * (r.valMinAbs.natAbs : ℝ) / p ≤ ‖stdAddChar r - 1‖ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let t : ℝ := π * r.valMinAbs / p
  have hchar : stdAddChar r = Complex.exp (Complex.I * (↑(2 * t) : ℂ)) := by
    conv_lhs => rw [← r.coe_valMinAbs, ZMod.stdAddChar_coe]
    unfold t
    push_cast
    congr 1
    ring
  have ht : |t| = π * (r.valMinAbs.natAbs : ℝ) / p := by
    simp [t, abs_div, abs_mul, abs_of_pos Real.pi_pos]
  have ht' : |t| ≤ π / 2 := by
    rw [ht, div_le_iff₀ hp]
    have h : (r.valMinAbs.natAbs : ℝ) * 2 ≤ p := by
      exact_mod_cast (show r.valMinAbs.natAbs * 2 ≤ p from by
        have := r.natAbs_valMinAbs_le
        omega)
    linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  rw [hchar, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ two_ne_zero,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin ht') zero_le_two)
  rw [ht]
  have := Real.pi_pos
  field_simp
  linarith

lemma phase_sum (z : ℂ) (hz : ‖z‖ = 1) {K : ℕ} (h : 4 ≤ K * ‖z - 1‖) :
    (K : ℝ) ≤ ∑ b ∈ range K, ‖1 - z ^ b‖ ^ 2 := by
  have hgeom : ‖∑ b ∈ range K, z ^ b‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    simpa [norm_pow, hz, one_add_one_eq_two] using norm_sub_le (z ^ K) 1
  have hsum : 2 * ‖∑ b ∈ range K, z ^ b‖ ≤ K := by
    have hz' : 0 < ‖z - 1‖ := by
      by_contra! hh
      linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) K) hh]
    apply le_of_mul_le_mul_right _ hz'
    linarith
  simp only [norm_sub_rev (1 : ℂ), ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  simp only [Complex.normSq_eq_norm_sq, norm_pow, hz, one_pow, map_one, mul_one,
    sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← Complex.re_sum]
  linarith [Complex.re_le_norm (∑ b ∈ range K, z ^ b)]

/-- The translation cost at one frequency, averaged over the first K shifts. -/
def cost (K : ℕ) (r : ZMod p) : ℝ :=
  (∑ b ∈ range K, ‖1 - stdAddChar r ^ b‖ ^ 2) / K

lemma cost_nonneg (K : ℕ) (r : ZMod p) : 0 ≤ cost K r := by
  unfold cost
  positivity

lemma cost_wrap (r : ZMod p) {K q : ℕ} (hq : 2 * q ≤ K)
    (hw : p / 2 < q * r.valMinAbs.natAbs) : 1 ≤ cost K r := by
  have h : p < K * r.valMinAbs.natAbs := by
    have h' := Nat.mul_le_mul_right r.valMinAbs.natAbs hq
    rw [mul_assoc] at h'
    omega
  have hK : 0 < K := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [cost, le_div_iff₀ (by positivity : (0 : ℝ) < K), one_mul]
  apply phase_sum _ (norm_char _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (chord r) (Nat.cast_nonneg K))
  rw [← mul_div_assoc, le_div_iff₀ hp]
  have h' : (p : ℝ) < K * (r.valMinAbs.natAbs : ℝ) := by exact_mod_cast h
  linarith

def mass (A : Finset (ZMod p)) (r : ZMod p) : ℝ := ‖coeff A r‖ ^ 2

lemma shift_bound (A : Finset (ZMod p)) {K : ℕ} (hK : 0 < K) :
    ∑ r, mass A r * cost K r ≤ (p : ℝ) * maxAffineError A K := by
  simp only [cost, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < K), sum_comm]
  apply le_trans (b := ∑ _b ∈ range K, (p : ℝ) * maxAffineError A K)
  · refine sum_le_sum fun b hb ↦ ?_
    have h := affine_bound A hK (mem_range.mp hb).le (by simp)
    simp only [Nat.cast_one, one_mul, ← nsmul_eq_mul b, AddChar.map_nsmul_eq_pow] at h
    apply le_trans _ h
    refine sum_le_sum fun r _ ↦ le_of_eq ?_
    rw [mass, ← mul_pow, ← norm_mul]
    congr 2
    ring
  · simp [mul_comm]

/-- Prime exponent in the absolute value of the centred representative. -/
def valuation (q : ℕ) (r : ZMod p) : ℝ := r.valMinAbs.natAbs.factorization q

omit [Fact p.Prime] in
lemma valuation_nonneg (q : ℕ) (r : ZMod p) : 0 ≤ valuation q r := Nat.cast_nonneg _

lemma valuation_step (r : ZMod p) (hr : r ≠ 0) {q : ℕ} (hq : q.Prime)
    (hs : q * r.valMinAbs.natAbs ≤ p / 2) :
    valuation q ((q : ZMod p) * r) = valuation q r + 1 := by
  have h : ((q : ZMod p) * r).valMinAbs.natAbs = q * r.valMinAbs.natAbs := by
    have he : (((q * r.valMinAbs.natAbs : ℕ) : ZMod p)).valMinAbs.natAbs =
        q * r.valMinAbs.natAbs := by
      rw [ZMod.valMinAbs_natCast_of_le_half hs, Int.natAbs_natCast]
    rw [Nat.cast_mul, natCast_natAbs_valMinAbs] at he
    split_ifs at he
    · exact he
    · rwa [mul_neg, natAbs_valMinAbs_neg] at he
  have hn : r.valMinAbs.natAbs ≠ 0 := by simpa [Int.natAbs_eq_zero, valMinAbs_eq_zero] using hr
  simp [valuation, h, Nat.factorization_mul hq.ne_zero hn, hq.factorization_self, add_comm]

/-- Away from wraparound, the truncated valuation grows by one until saturation. -/
lemma drift (r : ZMod p) {q K : ℕ} (hq : q.Prime) (hK : 2 * q ≤ K)
    {T : ℕ} :
    (if r = 0 then 0 else (T : ℝ)) ≤ valuation q r +
      T * (min (valuation q ((q : ZMod p) * r)) (T : ℝ) - min (valuation q r) (T : ℝ)) +
      T * ((T : ℝ) + 1) * cost K r := by
  have ht := Nat.cast_nonneg (α := ℝ) T
  have hc := cost_nonneg K r
  have hv := valuation_nonneg q r
  by_cases hr : r = 0
  · rw [ite_eq_left hr, hr, mul_zero, sub_self, mul_zero, add_zero]
    subst r
    positivity
  rw [ite_eq_right hr]
  by_cases hs : q * r.valMinAbs.natAbs ≤ p / 2
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [valuation_step r hr hq hs]
    by_cases ht' : r.valMinAbs.natAbs.factorization q < T
    · have h : valuation q r + 1 ≤ T := by
        unfold valuation
        exact_mod_cast Nat.succ_le_of_lt ht'
      rw [min_eq_left h, min_eq_left (by linarith : valuation q r ≤ T)]
      linarith
    · have h : (T : ℝ) ≤ valuation q r := by unfold valuation; exact_mod_cast le_of_not_gt ht'
      rw [min_eq_right (by linarith : (T : ℝ) ≤ valuation q r + 1), min_eq_right h]
      linarith
  · have h := cost_wrap r hK (lt_of_not_ge hs)
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (T : ℝ) * (T + 1 : ℝ))
    have ha := mul_nonneg ht (le_min (valuation_nonneg q ((q : ZMod p) * r)) ht)
    have hb := mul_le_mul_of_nonneg_left (min_le_right (valuation q r) (T : ℝ)) ht
    linarith

lemma weighted_change (x y : ℂ) {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    (‖x‖ ^ 2 - ‖y‖ ^ 2) * u ≤ ‖x‖ ^ 2 / 16 + 16 * t ^ 2 * ‖x - y‖ ^ 2 := by
  have hx := norm_nonneg x
  have h : ‖x‖ ^ 2 - ‖y‖ ^ 2 ≤ 2 * ‖x‖ * ‖x - y‖ := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_le_mul_of_nonneg_left (norm_sub_norm_le x y) hx]
  apply le_trans (mul_le_mul_of_nonneg_right h hu)
  apply le_trans (mul_le_mul_of_nonneg_left hut (by positivity : 0 ≤ 2 * ‖x‖ * ‖x - y‖))
  linarith [sq_nonneg (‖x‖ - 16 * t * ‖x - y‖)]

lemma dilation_bound (A : Finset (ZMod p)) {q K : ℕ} (hq : q ≤ K) (hp : (q : ZMod p) ≠ 0)
    (T : ℕ) :
    ∑ r, mass A r * (min (valuation q ((q : ZMod p) * r)) (T : ℝ) -
      min (valuation q r) (T : ℝ)) ≤
      ((p : ℝ) * A.card) / 16 + 16 * (T : ℝ) ^ 2 * (p * (maxAffineError A K : ℝ)) := by
  let u (r : ZMod p) := min (valuation q r) (T : ℝ)
  have he : ∑ r, mass A ((q : ZMod p) * r) * u ((q : ZMod p) * r) = ∑ r, mass A r * u r :=
    Equiv.sum_comp (Equiv.mulLeft₀ (q : ZMod p) hp) (fun r ↦ mass A r * u r)
  have h := affine_bound A hq (Nat.zero_le K) hp
  simp only [Nat.cast_zero, zero_mul, AddChar.map_zero_eq_one, one_mul] at h
  have hw := sum_le_sum (s := univ) fun (r : ZMod p) _ ↦
    weighted_change (coeff A r) (coeff A ((q : ZMod p) * r))
      (le_min (valuation_nonneg q ((q : ZMod p) * r)) (Nat.cast_nonneg T)) (min_le_right _ _)
  simp only [sub_mul, sum_sub_distrib, sum_add_distrib, ← sum_div, ← mul_sum, parseval] at hw
  simp only [mul_sub, sum_sub_distrib]
  unfold mass at *
  unfold u at he
  linarith only [hw, he, mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 16 * (T : ℝ) ^ 2)]

lemma mass_sum (A : Finset (ZMod p)) : ∑ r, mass A r = (p : ℝ) * A.card := parseval A

lemma mass_zero (A : Finset (ZMod p)) : mass A 0 = (A.card : ℝ) ^ 2 := by
  simp [mass, coeff, AddChar.map_zero_eq_one]

lemma mass_nonneg (A : Finset (ZMod p)) (r : ZMod p) : 0 ≤ mass A r := sq_nonneg _

lemma exponent_bound (A : Finset (ZMod p)) {q K : ℕ} (hq : q.Prime)
    (hK : 2 * q ≤ K) (hp : (q : ZMod p) ≠ 0) (T : ℕ) :
    (T : ℝ) * (p * (A.card : ℝ) - (A.card : ℝ) ^ 2) ≤
      (∑ r, mass A r * valuation q r) +
      T * ((p * (A.card : ℝ)) / 16 + 16 * (T : ℝ) ^ 2 * (p * (maxAffineError A K : ℝ))) +
      T * ((T : ℝ) + 1) * (p * (maxAffineError A K : ℝ)) := by
  have h := sum_le_sum (s := univ) fun (r : ZMod p) _ ↦
    mul_le_mul_of_nonneg_left (drift (T := T) r hq hK) (mass_nonneg A r)
  have he (r : ZMod p) :
      mass A r * (if r = 0 then 0 else (T : ℝ)) =
        T * (mass A r - if r = 0 then mass A r else 0) := by
    split <;> ring
  simp only [he, mul_add (mass A _), mul_left_comm (mass A _) (T : ℝ),
    mul_left_comm (mass A _) ((T : ℝ) * (T + 1)), sum_add_distrib, ← mul_sum,
    sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, mass_zero, mass_sum] at h
  have hd := dilation_bound A (by omega : q ≤ K) hp T
  have hs := shift_bound A (by have := hq.pos; omega : 0 < K)
  linarith only [h, mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg T),
    mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (T : ℝ) * (T + 1))]

lemma density_bounds {P a : ℝ} (hp : 0 < P) (h : |a / P - 1 / 2| ≤ 1 / 4) :
    3 * P ^ 2 / 16 ≤ P * a - a ^ 2 ∧ P * a ≤ P ^ 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have h₁ := (le_div_iff₀ hp).mp (show 1 / 4 ≤ a / P by linarith)
  have h₂ := (div_le_iff₀ hp).mp (show a / P ≤ 3 / 4 by linarith)
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  · nlinarith

/-- At small affine error, each small prime contributes a large mean exponent. -/
lemma exponent_lower (A : Finset (ZMod p)) {q K : ℕ} (hq : q.Prime)
    (hK : 2 * q ≤ K) (hp : q < p) (T : ℕ)
    (hd : |(A.card : ℝ) / p - 1 / 2| ≤ 1 / 4)
    (he : (maxAffineError A K : ℝ) / p ≤ 1 / (16 * (16 * (T : ℝ) ^ 2 + T + 1))) :
    (T : ℝ) * p ^ 2 / 16 ≤ ∑ r, mass A r * valuation q r := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hq' : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ (Nat.le_of_dvd hq.pos h).not_gt hp
  obtain ⟨h₁, h₂⟩ := density_bounds hp' hd
  have herr := (div_le_div_iff₀ hp' (by positivity)).mp he
  have ht := Nat.cast_nonneg (α := ℝ) T
  linarith only [exponent_bound A hq hK hq' T, mul_le_mul_of_nonneg_left h₁ ht,
    mul_le_mul_of_nonneg_left h₂ ht, mul_le_mul_of_nonneg_left herr (mul_nonneg ht hp'.le)]

lemma log_budget (n N : ℕ) :
    ∑ q ∈ N.primesLE, (n.factorization q : ℝ) * Real.log q ≤ Real.log n := by
  rw [Real.log_nat_eq_sum_factorization n, Finsupp.sum]
  apply le_trans (b := ∑ q ∈ N.primesLE ∪ n.factorization.support,
      (n.factorization q : ℝ) * Real.log q)
  · apply sum_le_sum_of_subset_of_nonneg subset_union_left
    intro q _ _
    apply mul_nonneg (Nat.cast_nonneg _)
    rcases q.eq_zero_or_pos with rfl | h
    · simp
    · exact Real.log_nonneg (by exact_mod_cast h)
  · apply le_of_eq
    symm
    apply sum_subset subset_union_right
    exact fun q _ h ↦ by simp [Finsupp.notMem_support_iff.mp h]

lemma valuation_budget (r : ZMod p) (N : ℕ) :
    ∑ q ∈ N.primesLE, valuation q r * Real.log q ≤ Real.log p := by
  apply (log_budget _ N).trans
  rcases r.valMinAbs.natAbs.eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_le)
  · apply Real.log_le_log (by positivity)
    exact_mod_cast r.natAbs_valMinAbs_le.trans (Nat.div_le_self p 2)

/-- A finite inequality for all primes up to a cutoff N below p and at most K / 2. -/
lemma finite_obstruction (A : Finset (ZMod p)) {K N : ℕ} (hN : 2 * N ≤ K) (hp : N < p)
    (T : ℕ) (hd : |(A.card : ℝ) / p - 1 / 2| ≤ 1 / 4)
    (he : (maxAffineError A K : ℝ) / p ≤ 1 / (16 * (16 * (T : ℝ) ^ 2 + T + 1))) :
    T * Chebyshev.theta N ≤ 16 * Real.log p := by
  have h₁ : (T : ℝ) * (p : ℝ) ^ 2 / 16 * Chebyshev.theta N ≤
      ∑ q ∈ N.primesLE, (∑ r, mass A r * valuation q r) * Real.log q := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, mul_sum]
    refine sum_le_sum fun q hq ↦ ?_
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hq
    exact mul_le_mul_of_nonneg_right (exponent_lower A hpr (by omega) (hle.trans_lt hp) T hd he)
      (Real.log_nonneg (by exact_mod_cast hpr.one_le))
  simp only [sum_mul, mul_assoc] at h₁
  rw [sum_comm] at h₁
  simp only [← mul_sum] at h₁
  have h₂ := sum_le_sum (s := univ) fun (r : ZMod p) _ ↦
    mul_le_mul_of_nonneg_left (valuation_budget r N) (mass_nonneg A r)
  rw [← sum_mul, mass_sum] at h₂
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h₃ := mul_le_mul_of_nonneg_right (density_bounds (by positivity) hd).2
    (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_le : (1 : ℝ) ≤ p))
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < (p : ℝ) ^ 2)
  linarith only [h₁.trans (h₂.trans h₃)]

/-- A weak linear lower bound suffices. Use the known lower bound for ψ at integer
arguments together with ψ − θ = o(x). -/
lemma theta_lower :
    ∀ᶠ x : ℝ in atTop, Real.log 2 / 4 * x ≤ Chebyshev.theta x := by
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  filter_upwards [Chebyshev.isLittleO_psi_sub_theta_id.bound
    (by positivity : 0 < Real.log 2 / 4), eventually_ge_atTop 16] with x hh hx
  have hfloor := Nat.lt_floor_add_one x
  have hN : 7 ≤ ⌊x⌋₊ := by
    exact_mod_cast (show (7 : ℝ) ≤ ⌊x⌋₊ by linarith)
  have hpsi := Chebyshev.psi_ge_of_seven_le hN
  rw [← Chebyshev.psi_eq_psi_coe_floor] at hpsi
  rw [Pi.sub_apply, Real.norm_eq_abs, id_eq, Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < x)] at hh
  linarith [le_trans (le_abs_self _) hh, mul_lt_mul_of_pos_right hfloor hlog,
    mul_le_mul_of_nonneg_right hx hlog.le]

/-- The uniform obstruction from [MTX26, Proposition 2.1]. For every fixed $c>0$, some
$\varepsilon>0$ works for all sufficiently large primes. If $K \ge c\log p$, every set
within $\varepsilon$ of half density has normalized error greater than $\varepsilon$. -/
theorem green_90.variants.obstruction (c : ℝ) (hc : 0 < c) :
    ∃ ε > (0 : ℝ), ∀ᶠ (p : Nat.Primes) in primesAtTop, ∀ (K : ℕ+) (A : Finset (ZMod p)),
      c * Real.log (p : ℝ) ≤ (K : ℝ) → |(A.card : ℝ) / (p : ℝ) - 1 / 2| ≤ ε →
      ε < (maxAffineError A K : ℝ) / (p : ℝ) := by
  let d := min (c / 2) 1
  have hd : 0 < d := by unfold d; positivity
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨T, hT⟩ := exists_nat_gt (16 / (Real.log 2 / 4 * d))
  have hT' := (div_lt_iff₀ (by positivity)).mp hT
  refine ⟨min (1 / 4) (1 / (16 * (16 * (T : ℝ) ^ 2 + T + 1))), by positivity, ?_⟩
  have hlim : Tendsto (fun p : Nat.Primes ↦ d * Real.log (p : ℝ)) primesAtTop atTop :=
    Tendsto.const_mul_atTop hd (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_comap :
        Tendsto ((↑) : Nat.Primes → ℕ) primesAtTop atTop)))
  filter_upwards [hlim.eventually theta_lower] with p hθ
  intro K A hK hA
  by_contra! he
  have : Fact (p : ℕ).Prime := ⟨p.property⟩
  have hp : (1 : ℝ) < p := by exact_mod_cast p.property.one_lt
  have hlog := Real.log_pos hp
  let N := ⌊d * Real.log (p : ℝ)⌋₊
  have hN : 2 * N ≤ (K : ℕ) := by
    have hl : d ≤ c / 2 := min_le_left _ _
    have hf : (N : ℝ) ≤ d * Real.log (p : ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast (show 2 * (N : ℝ) ≤ (K : ℝ) by
      linarith [mul_le_mul_of_nonneg_right hl hlog.le])
  have hNp : N < (p : ℕ) := by
    apply (Nat.floor_lt (by positivity : 0 ≤ d * Real.log (p : ℝ))).mpr
    have hl : d ≤ 1 := min_le_right _ _
    linarith [mul_le_mul_of_nonneg_right hl hlog.le, Real.log_le_sub_one_of_pos (by linarith :
      0 < (p : ℝ))]
  have h := finite_obstruction A hN hNp T (hA.trans (min_le_left _ _))
    (le_trans he (min_le_right _ _))
  rw [Chebyshev.theta_eq_theta_coe_floor] at hθ
  have h' := mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg T)
  linarith only [h'.trans h, mul_lt_mul_of_pos_right hT' hlog]

end

end Green90Obstruction

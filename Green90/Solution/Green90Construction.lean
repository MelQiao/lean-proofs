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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Green's problem 90, construction

Statement and definitions adapted from Formal Conjectures, commit
685248b9d6c7d694d8f07fa39723ebd7d4c32768, FormalConjectures/GreensOpenProblems/90.lean.
Mathematical source: Jie Ma, Quanyu Tang and Max Wenqiang Xu,
*Almost Affine Invariance Over Prime Fields: Green Problem 90*,
https://arxiv.org/abs/2605.13454, Proposition 3.1.

We take integer affine maps with signed divisors as slopes. Outside a small
collision set, the orbit of each point has full size. This permits a deterministic
variant of the construction: keep adding inverse images of carefully selected
points until the union reaches half density.
-/

@[expose] public section

open Filter Asymptotics Finset
open scoped Topology symmDiff

namespace Green90Construction

/-- The image of $A$ under $x \mapsto ax+b$ in $\mathbb Z/p\mathbb Z$. -/
def affineImage {p : ℕ} (A : Finset (ZMod p)) (a b : ZMod p) : Finset (ZMod p) :=
  A.image fun x ↦ a * x + b

/-- The maximum of $|A \mathbin{\triangle} (aA+b)|$ over integer coefficients
$1 \le |a| \le K$, $|b| \le K$ with $p \nmid a$. The empty maximum is zero. -/
def maxAffineError {p : ℕ} (A : Finset (ZMod p)) (K : ℕ) : ℕ :=
  let box := (Finset.range (2 * K + 1)).image fun (i : ℕ) ↦ (i : ℤ) - K
  (box.filter fun a ↦ ¬ (p : ℤ) ∣ a).sup fun a ↦
    box.sup fun b ↦ (A ∆ affineImage A a b).card

/-- A nonzero multiplier gives an affine permutation of a prime field. -/
theorem card_affineImage {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) : (affineImage A a b).card = A.card := by
  apply Finset.card_image_of_injective
  intro x y h
  exact mul_left_cancel₀ ha (add_right_cancel h)

/-- For an affine permutation, symmetric difference counts twice the points lost from $A$. -/
theorem card_symmDiff_affineImage {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) :
    (A ∆ affineImage A a b).card = 2 * (A \ affineImage A a b).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
    Finset.card_sdiff_comm (card_affineImage A ha b), two_mul]

/-- The filter in which the prime modulus tends to infinity. -/
def primesAtTop : Filter Nat.Primes := comap ((↑) : Nat.Primes → ℕ) atTop

/-- Some family of sets has density tending to $1/2$ and normalized maximum error tending to
zero as $p$ runs through the primes. Both limits concern the same family. -/
def AdmitsAlmostInvariantSets (K : Nat.Primes → ℕ+) : Prop :=
  ∃ A : (p : Nat.Primes) → Finset (ZMod p),
    Tendsto (fun p ↦ ((A p).card : ℝ) / (p : ℝ)) primesAtTop (𝓝 (1 / 2 : ℝ)) ∧
    Tendsto (fun p ↦ (maxAffineError (A p) (K p) : ℝ) / (p : ℝ)) primesAtTop (𝓝 0)


/-- Fraction of a product box lost when each side is shortened. -/
private lemma box_loss (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ q ∈ s, f q ∈ Set.Icc (0 : ℝ) 1) :
    1 - ∏ q ∈ s, f q ≤ ∑ q ∈ s, (1 - f q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have hs : ∀ q ∈ s, f q ∈ Set.Icc (0 : ℝ) 1 :=
      fun q hq ↦ hf q (mem_insert_of_mem hq)
    have hs' : ∏ q ∈ s, f q ≤ 1 :=
      prod_le_one₀ (fun q hq ↦ (hs q hq).1) (fun q hq ↦ (hs q hq).2)
    nlinarith [(hf a (mem_insert_self a s)).2, ih hs]

private lemma divisor_count {d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    (d.divisors.card : ℝ) =
      ∏ q ∈ n.primeFactors, ((d.factorization q : ℝ) + 1) := by
  rw [Nat.card_divisors (ne_zero_of_dvd_ne_zero hn hd), Nat.cast_prod]
  push_cast
  apply prod_subset (Nat.primeFactors_mono hd hn)
  intro q _ hq
  rw [← Nat.support_factorization] at hq
  simp [Finsupp.notMem_support_iff.mp hq]

private lemma log_factorization {d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    Real.log d = ∑ q ∈ n.primeFactors, (d.factorization q : ℝ) * Real.log q := by
  have h : d = ∏ q ∈ n.primeFactors, q ^ d.factorization q := by
    refine (Nat.prod_primeFactors_pow_factorization (ne_zero_of_dvd_ne_zero hn hd)).trans
      (prod_subset (Nat.primeFactors_mono hd hn) ?_)
    intro q _ hq
    rw [← Nat.support_factorization] at hq
    simp [Finsupp.notMem_support_iff.mp hq]
  conv_lhs => rw [h, Nat.cast_prod]
  simp only [Nat.cast_pow]
  rw [Real.log_prod fun q hq ↦ pow_ne_zero _ (by exact_mod_cast
    (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  simp only [Real.log_pow]

private def scale (K L : ℕ) : ℕ := (K + 1).lcmUpto ^ L

private lemma scale_pos (K L : ℕ) : 0 < scale K L :=
  pow_pos (Nat.lcmUpto_pos _) L

private lemma dvd_scale {a K L : ℕ} (ha : 0 < a) (hak : a ≤ K) (hL : 0 < L) :
    a ∣ scale K L := by
  have h : a ∣ (K + 1).lcmUpto :=
    dvd_lcm (f := id) (mem_Icc.mpr ⟨ha, by omega⟩)
  exact h.trans (dvd_pow_self _ hL.ne')

private lemma scale_width {K L q : ℕ} (hL : 0 < L)
    (hq : q ∈ (scale K L).primeFactors) :
    L * Real.log (↑(K + 1 : ℕ)) ≤
      2 * (((scale K L).factorization q : ℝ) + 1) * Real.log q := by
  rw [scale, Nat.primeFactors_pow _ hL.ne', Nat.primeFactors_lcmUpto, Nat.mem_primesLE] at hq
  rw [scale, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_lcmUpto _ hq.2, Nat.cast_mul]
  have hh : (1 : ℝ) ≤ Nat.log q (K + 1) := by
    exact_mod_cast Nat.log_pos hq.2.one_lt hq.1
  have h : Real.log (↑(K + 1 : ℕ)) ≤ Real.log ((q : ℝ) ^ (Nat.log q (K + 1)).succ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast
      (Nat.lt_pow_succ_log_self hq.2.one_lt (K + 1)).le)
  conv_rhs at h => rw [Real.log_pow, Nat.cast_succ]
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg L)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) L])
    (Real.log_natCast_nonneg _)

/-- The integer slope box is the divisor set of a power of an lcm. -/
private lemma slope_loss {a K L : ℕ} (hk : 0 < K) (hL : 0 < L)
    (ha : 0 < a) (hak : a ≤ K) :
    let Q := scale K L
    L * Q.divisors.card ≤ L * (Q / a).divisors.card + 2 * Q.divisors.card := by
  let Q := scale K L
  have hn : Q ≠ 0 := (scale_pos K L).ne'
  have hd : a ∣ Q := dvd_scale ha hak hL
  have hle : ∀ q, a.factorization q ≤ Q.factorization q :=
    (Nat.factorization_le_iff_dvd ha.ne' hn).mpr hd
  let f := fun q ↦ (((Q / a).factorization q : ℝ) + 1) / ((Q.factorization q : ℝ) + 1)
  have hf (q : ℕ) : 1 - f q = (a.factorization q : ℝ) / (Q.factorization q + 1 : ℝ) := by
    dsimp [f]
    rw [Nat.factorization_div hd, Finsupp.tsub_apply, Nat.cast_sub (hle q)]
    field_simp
    ring
  have hb := box_loss Q.primeFactors f (by
    intro q _
    refine ⟨by unfold f; positivity, ?_⟩
    have h : 0 ≤ 1 - f q := by rw [hf]; positivity
    linarith)
  have hp : ∏ q ∈ Q.primeFactors, f q =
      ((Q / a).divisors.card : ℝ) / Q.divisors.card := by
    rw [divisor_count hn (Nat.div_dvd_of_dvd hd), divisor_count hn (dvd_refl Q)]
    exact prod_div_distrib _ _
  rw [hp] at hb
  let z := Real.log (↑(K + 1 : ℕ))
  have hz : 0 < z := Real.log_pos (by exact_mod_cast Nat.succ_lt_succ hk)
  have hu : (L * z) * (1 - ((Q / a).divisors.card : ℝ) / Q.divisors.card) ≤ 2 * z := by
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (L : ℝ) * z)).trans ?_
    calc
      _ ≤ 2 * Real.log a := by
        rw [log_factorization hn hd, mul_sum, mul_sum]
        refine sum_le_sum fun q hq ↦ ?_
        rw [hf, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith only [mul_le_mul_of_nonneg_right (scale_width hL hq)
          (Nat.cast_nonneg (α := ℝ) (a.factorization q))]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (by exact_mod_cast (show a ≤ K + 1 by omega))) (by norm_num)
  have hc : 0 < (Q.divisors.card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
  field_simp at hu
  change L * Q.divisors.card ≤ L * (Q / a).divisors.card + 2 * Q.divisors.card
  have h : (L : ℝ) * Q.divisors.card ≤ (L : ℝ) * (Q / a).divisors.card + 2 * Q.divisors.card :=
    by linarith
  exact_mod_cast h

private def slopes (Q : ℕ) : Finset ℤ :=
  Q.divisors.image (fun d : ℕ ↦ (d : ℤ)) ∪ Q.divisors.image (fun d : ℕ ↦ -(d : ℤ))

private lemma mem_slopes {d : ℤ} {Q : ℕ} :
    d ∈ slopes Q ↔ d.natAbs ∈ Q.divisors := by
  simp only [slopes, mem_union, mem_image]
  constructor
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) <;> simpa using he
  · intro hd
    rcases Int.natAbs_eq_iff.mp (rfl : d.natAbs = d.natAbs) with h | h
    · exact Or.inl ⟨_, hd, h.symm⟩
    · exact Or.inr ⟨_, hd, h.symm⟩

private lemma card_slopes (Q : ℕ) : (slopes Q).card = 2 * Q.divisors.card := by
  unfold slopes
  rw [card_union_of_disjoint, card_image_of_injective, card_image_of_injective, two_mul]
  · exact fun x y h ↦ by simpa using h
  · exact fun x y h ↦ by simpa using h
  · rw [disjoint_left]
    intro d hd hd'
    obtain ⟨x, hx, hx'⟩ := mem_image.mp hd
    obtain ⟨y, _, hy'⟩ := mem_image.mp hd'
    have := Nat.pos_of_mem_divisors hx
    omega

private def frame (Q T : ℕ) : Finset (ℤ × ℤ) :=
  slopes Q ×ˢ Ico (-(T : ℤ)) (T : ℤ)

private lemma card_frame (Q T : ℕ) : (frame Q T).card = 4 * Q.divisors.card * T := by
  rw [frame, card_product, card_slopes, Int.card_Ico,
    show ((T : ℤ) - -T).toNat = 2 * T by omega]
  ring

private lemma mem_frame {u : ℤ × ℤ} {Q T : ℕ} :
    u ∈ frame Q T ↔ u.1.natAbs ∈ Q.divisors ∧ -(T : ℤ) ≤ u.2 ∧ u.2 < (T : ℤ) := by
  rw [frame, mem_product, mem_slopes, mem_Ico]

private lemma frame_subset {Q Q' T T' : ℕ} (hq : Q ≠ 0) (hd : Q' ∣ Q) (ht : T' ≤ T) :
    frame Q' T' ⊆ frame Q T := by
  intro u hu
  obtain ⟨hu, h₁, h₂⟩ := mem_frame.mp hu
  exact mem_frame.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hu).1.trans hd, hq⟩,
    by omega, by omega⟩

private lemma frame_loss {a K L : ℕ} (hk : 0 < K) (hL : 0 < L)
    (ha : 0 < a) (hak : a ≤ K) :
    let Q := scale K L
    let B := K * Q
    let T := L * B
    L * (frame Q T \ frame (Q / a) (T - B)).card ≤ 3 * (frame Q T).card := by
  let Q := scale K L
  let B := K * Q
  let T := L * B
  have hd : a ∣ Q := dvd_scale ha hak hL
  have hQ : Q ≠ 0 := (scale_pos K L).ne'
  have hT : B ≤ T := Nat.le_mul_of_pos_left B hL
  have hs := frame_subset hQ (Nat.div_dvd_of_dvd hd) (Nat.sub_le T B)
  dsimp only
  rw [card_sdiff_of_subset hs, Nat.mul_sub, tsub_le_iff_right, card_frame, card_frame]
  have h : L * Q.divisors.card ≤ L * (Q / a).divisors.card + 2 * Q.divisors.card :=
    slope_loss hk hL ha hak
  have hd' : (Q / a).divisors.card ≤ Q.divisors.card := by
    rw [← Nat.divisors_filter_dvd_of_dvd hQ (Nat.div_dvd_of_dvd hd)]
    exact card_filter_le _ _
  change L * (4 * Q.divisors.card * T) ≤
    3 * (4 * Q.divisors.card * T) + L * (4 * (Q / a).divisors.card * (T - B))
  rw [Nat.mul_sub, Nat.mul_sub, ← Nat.add_sub_assoc (by gcongr)]
  apply Nat.le_sub_of_add_le
  unfold T
  nlinarith only [Nat.mul_le_mul_right (4 * (L * B)) h, Nat.mul_le_mul_right (4 * L * B) hd']

section

variable {p : ℕ} [Fact p.Prime] {Q T : ℕ}

private def act (u : ℤ × ℤ) (x : ZMod p) : ZMod p := u.1 * x + u.2

/-- All points whose orbit under the box meets the seed y. -/
private def tile (F : Finset (ℤ × ℤ)) (y : ZMod p) : Finset (ZMod p) :=
  F.image fun u ↦ (y - u.2) / (u.1 : ZMod p)

private lemma cast_inj_small {i j : ℤ} (h : i.natAbs + j.natAbs < p)
    (e : (i : ZMod p) = j) : i = j := by
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (p : ℤ))
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub, e, sub_self])
  · simpa using (Int.natAbs_sub_le i j).trans_lt h

private lemma act_iff {u : ℤ × ℤ} (hu : u ∈ frame Q T) (hq : 2 * Q < p)
    (x y : ZMod p) : act u x = y ↔ (y - u.2) / (u.1 : ZMod p) = x := by
  have h : (u.1 : ZMod p) ≠ 0 := by
    intro h
    have h₁ := (mem_frame.mp hu).1
    have h₂ := Nat.divisor_le h₁
    have h₃ := Nat.pos_of_mem_divisors h₁
    have hz := cast_inj_small (p := p) (i := u.1) (j := 0) (by omega) (by simpa using h)
    omega
  rw [div_eq_iff h, mul_comm x, sub_eq_iff_eq_add]
  exact eq_comm

private lemma collides_at_most_once (hq : 2 * Q < p) (ht : 2 * T < p)
    {u v : ℤ × ℤ} (hu : u ∈ frame Q T) (hv : v ∈ frame Q T) :
    (univ.filter fun x : ZMod p ↦ u ≠ v ∧ act u x = act v x).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨_, hne, hx⟩ := mem_filter.mp hx
  have hy := (mem_filter.mp hy).2.2
  unfold act at hx hy
  have hd : (u.1 : ZMod p) ≠ v.1 := by
    intro hd
    rw [hd] at hx
    obtain ⟨hu₁, hu₂, hu₃⟩ := mem_frame.mp hu
    obtain ⟨hv₁, hv₂, hv₃⟩ := mem_frame.mp hv
    have := Nat.divisor_le hu₁
    have := Nat.divisor_le hv₁
    exact hne (Prod.ext (cast_inj_small (by omega) hd)
      (cast_inj_small (p := p) (by omega) (add_left_cancel hx)))
  apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
  linear_combination hx - hy

private def exceptional (F : Finset (ℤ × ℤ)) : Finset (ZMod p) :=
  (F ×ˢ F).biUnion fun r ↦ univ.filter fun x ↦ r.1 ≠ r.2 ∧ act r.1 x = act r.2 x

private lemma exceptional_card (hq : 2 * Q < p) (ht : 2 * T < p) :
    (exceptional (p := p) (frame Q T)).card ≤ (frame Q T).card ^ 2 := by
  let F := frame Q T
  unfold exceptional
  refine card_biUnion_le.trans ?_
  have h : F.card ^ 2 = ∑ _ ∈ F ×ˢ F, (1 : ℕ) := by simp [sq]
  rw [h]
  exact sum_le_sum fun r hr ↦
    collides_at_most_once hq ht (mem_product.mp hr).1 (mem_product.mp hr).2

private lemma orbit_card {F : Finset (ℤ × ℤ)} {x : ZMod p}
    (hx : x ∉ exceptional F) : (F.image fun u ↦ act u x).card = F.card := by
  apply card_image_of_injOn
  intro u hu v hv h
  by_contra hne
  exact hx (mem_biUnion.mpr ⟨(u, v), mem_product.mpr ⟨hu, hv⟩,
    mem_filter.mpr ⟨mem_univ _, hne, h⟩⟩)

/-- Among p possible seeds one tile covers at least a quarter of its nominal size
in new points whenever fewer than half the field has been covered. -/
private lemma find_tile (hq : 2 * Q < p) (ht : 2 * T < p)
    (hs : 4 * (frame Q T).card ^ 2 ≤ p) (A : Finset (ZMod p)) (hA : 2 * A.card < p) :
    ∃ y : ZMod p, (frame Q T).card ≤ 4 * (tile (frame Q T) y \ A).card := by
  let F := frame Q T
  let G := univ \ (A ∪ exceptional F)
  have hG : p ≤ 4 * G.card := by
    have h := card_union_le A (exceptional F)
    have he : (exceptional (p := p) F).card ≤ F.card ^ 2 := exceptional_card hq ht
    rw [show G = univ \ (A ∪ exceptional F) from rfl,
      card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card]
    change 4 * F.card ^ 2 ≤ p at hs
    omega
  obtain ⟨y, _, hy⟩ := exists_max_image univ (fun y : ZMod p ↦ (tile F y \ A).card)
    univ_nonempty
  refine ⟨y, ?_⟩
  have hsum : G.card * F.card ≤ p * (tile F y \ A).card := by
    calc
      _ = ∑ x ∈ G, ∑ z : ZMod p, if z ∈ F.image (fun u ↦ act u x) then 1 else 0 := by
        rw [← smul_eq_mul, ← sum_const]
        refine sum_congr rfl fun x hx ↦ ?_
        have h : x ∉ exceptional F := fun h ↦ (mem_sdiff.mp hx).2 (mem_union_right _ h)
        simp [orbit_card h]
      _ ≤ ∑ _z : ZMod p, (tile F y \ A).card := by
        rw [sum_comm]
        refine sum_le_sum fun z _ ↦ le_trans ?_ (hy z (mem_univ _))
        rw [sum_boole, Nat.cast_id]
        apply card_le_card
        intro x hx
        obtain ⟨hx, hz⟩ := mem_filter.mp hx
        obtain ⟨u, hu, hu'⟩ := mem_image.mp hz
        exact mem_sdiff.mpr ⟨mem_image.mpr ⟨u, hu, (act_iff hu hq x z).mp hu'⟩,
          fun h ↦ (mem_sdiff.mp hx).2 (mem_union_left _ h)⟩
      _ = _ := by rw [sum_const, card_univ, ZMod.card, smul_eq_mul]
  apply Nat.le_of_mul_le_mul_left _ (Fact.out : p.Prime).pos
  change p * F.card ≤ p * (4 * (tile F y \ A).card)
  nlinarith only [Nat.mul_le_mul_right F.card hG, hsum]

/-- Precomposition by x ↦ ax+b preserves every index in a slightly smaller box. -/
private lemma compose_mem {a b : ℤ} {K : ℕ} (hq : Q ≠ 0) (ha : a.natAbs ∣ Q)
    (hb : b.natAbs ≤ K) (ht : K * Q ≤ T)
    {u : ℤ × ℤ} (hu : u ∈ frame (Q / a.natAbs) (T - K * Q)) :
    (u.1 * a, u.1 * b + u.2) ∈ frame Q T := by
  obtain ⟨hd, hj, hj'⟩ := mem_frame.mp hu
  have h : u.1.natAbs ≤ Q := (Nat.divisor_le hd).trans (Nat.div_le_self _ _)
  have h' : (u.1 * b).natAbs ≤ K * Q := by
    rw [Int.natAbs_mul, mul_comm]
    exact Nat.mul_le_mul hb h
  have hmul := (Nat.dvd_div_iff_mul_dvd ha).mp (Nat.mem_divisors.mp hd).1
  refine mem_frame.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hq⟩, ?_, ?_⟩
  · simpa [Int.natAbs_mul, mul_comm] using hmul
  · dsimp; omega
  · dsimp; omega

private lemma tile_error {K L : ℕ} (hk : 0 < K) (hL : 0 < L)
    (hq : 2 * scale K L < p) (y : ZMod p)
    {a b : ℤ} (ha : (a : ZMod p) ≠ 0) (hak : a.natAbs ≤ K) (hb : b.natAbs ≤ K) :
    let Q := scale K L
    let F := frame Q (L * (K * Q))
    L * (tile F y \ affineImage (tile F y) a b).card ≤ 3 * F.card := by
  let Q := scale K L
  let T := L * (K * Q)
  let F := frame Q T
  let I := frame (Q / a.natAbs) (T - K * Q)
  have hapos : 0 < a.natAbs := Int.natAbs_pos.mpr (by rintro rfl; simp at ha)
  have hd := dvd_scale hapos hak hL
  suffices h : tile F y \ affineImage (tile F y) a b ⊆ tile (F \ I) y from
    (Nat.mul_le_mul_left L ((card_le_card h).trans card_image_le)).trans
      (frame_loss hk hL hapos hak)
  intro z hz
  obtain ⟨hz, hbad⟩ := mem_sdiff.mp hz
  obtain ⟨u, hu, hu'⟩ := mem_image.mp hz
  refine mem_image.mpr ⟨u, mem_sdiff.mpr ⟨hu, ?_⟩, hu'⟩
  intro hi
  let x := (z - b) / (a : ZMod p)
  have hx : (a : ZMod p) * x + b = z := by
    unfold x
    field_simp
    ring
  apply hbad
  refine mem_image.mpr ⟨x, ?_, hx⟩
  have hv : (u.1 * a, u.1 * b + u.2) ∈ F :=
    compose_mem (scale_pos K L).ne' hd hb (Nat.le_mul_of_pos_left _ hL) hi
  refine mem_image.mpr ⟨_, hv, (act_iff hv hq x y).mp ?_⟩
  have he := (act_iff hu hq z y).mpr hu'
  rw [← hx] at he
  unfold act at *
  push_cast
  linear_combination he

private def stable (A : Finset (ZMod p)) (K L : ℕ) : Prop :=
  ∀ a b : ℤ, (a : ZMod p) ≠ 0 → a.natAbs ≤ K → b.natAbs ≤ K →
    L * (A \ affineImage A a b).card ≤ 12 * A.card

private lemma stable_union {A B : Finset (ZMod p)} {K L : ℕ} (hA : stable A K L)
    (hB : ∀ a b : ℤ, (a : ZMod p) ≠ 0 → a.natAbs ≤ K → b.natAbs ≤ K →
      L * (B \ affineImage B a b).card ≤ 12 * (B \ A).card) :
    stable (A ∪ B) K L := by
  intro a b ha hak hb
  have h : ((A ∪ B) \ affineImage (A ∪ B) a b) ⊆
      (A \ affineImage A a b) ∪ (B \ affineImage B a b) := by
    rw [affineImage, image_union]
    intro x hx
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    rcases mem_union.mp hx with h | h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h, fun he ↦ hn (mem_union_left _ he)⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h, fun he ↦ hn (mem_union_right _ he)⟩)
  refine (Nat.mul_le_mul_left L ((card_le_card h).trans (card_union_le _ _))).trans ?_
  rw [Nat.mul_add, show (A ∪ B).card = A.card + (B \ A).card by
    have h₁ := card_union_add_card_inter A B
    have h₂ := card_sdiff_add_card_inter B A
    rw [inter_comm] at h₂
    omega, Nat.mul_add]
  exact Nat.add_le_add (hA a b ha hak hb) (hB a b ha hak hb)

private lemma stable_bound {A : Finset (ZMod p)} {K L : ℕ} (hA : stable A K L)
    (hL : 0 < L) : L * maxAffineError A K ≤ 24 * p := by
  rw [mul_comm, ← Nat.le_div_iff_mul_le hL]
  unfold maxAffineError
  refine Finset.sup_le fun a ha ↦ Finset.sup_le fun b hb ↦ ?_
  obtain ⟨ha, h₀⟩ := mem_filter.mp ha
  have h : (a : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h₀
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
  rw [mem_range] at hi hj
  rw [Nat.le_div_iff_mul_le hL, card_symmDiff_affineImage A h]
  have hp : A.card ≤ p := by simpa [ZMod.card] using card_le_univ A
  nlinarith only [hp, hA _ ((j : ℤ) - K) h (by omega) (by omega)]

private lemma greedy {K L : ℕ} (hk : 0 < K) (hL : 0 < L)
    (hq : 2 * scale K L < p) (ht : 2 * (L * (K * scale K L)) < p)
    (hs : 4 * (frame (scale K L) (L * (K * scale K L))).card ^ 2 ≤ p) :
    ∃ A : Finset (ZMod p), p ≤ 2 * A.card ∧
      2 * A.card ≤ p + 2 * (frame (scale K L) (L * (K * scale K L))).card ∧
      L * maxAffineError A K ≤ 24 * p := by
  classical
  let F := frame (scale K L) (L * (K * scale K L))
  let C := univ.filter fun A : Finset (ZMod p) ↦ stable A K L ∧ 2 * A.card ≤ p + 2 * F.card
  have hc : C.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [stable]⟩⟩
  obtain ⟨A, hA, hm⟩ := exists_max_image C card hc
  obtain ⟨_, hA, hsize⟩ := mem_filter.mp hA
  refine ⟨A, ?_, hsize, stable_bound hA hL⟩
  by_contra! h
  obtain ⟨y, hy⟩ := find_tile hq ht hs A h
  let B := tile F y
  change F.card ≤ 4 * (B \ A).card at hy
  have hB : B.card ≤ F.card := card_image_le
  have hu : A ∪ B ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _, stable_union hA ?_, ?_⟩
    · intro a b ha hak hb
      exact (tile_error hk hL hq y ha hak hb).trans (by
        change 3 * F.card ≤ 12 * (B \ A).card
        omega)
    · have := card_union_le A B
      omega
  have hp : 0 < F.card := by
    have hq' := scale_pos K L
    have hd : 0 < (scale K L).divisors.card :=
      card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hq'.ne'⟩
    unfold F
    rw [card_frame]
    positivity
  have h₁ := card_union_add_card_inter A B
  have h₂ := card_sdiff_add_card_inter B A
  rw [inter_comm] at h₂
  have := hm _ hu
  omega

end

private noncomputable def score {p : ℕ} (K : ℕ) (A : Finset (ZMod p)) : ℝ :=
  max |(A.card : ℝ) / p - 1 / 2| ((maxAffineError A K : ℝ) / p)

private def budget (K L : ℕ) : ℕ := 8 * L ^ 2 * K * scale K L ^ 2

private lemma finite_construction {p K L : ℕ} [Fact p.Prime]
    (hk : 0 < K) (hL : 0 < L) (hb : budget K L ^ 2 < p) :
    ∃ A : Finset (ZMod p), (L : ℝ) * score K A ≤ 24 := by
  let Q := scale K L
  let T := L * (K * Q)
  let F := frame Q T
  have hQ : 0 < Q := scale_pos K L
  have hT : 0 < T := by unfold T; positivity
  have hN : budget K L = 8 * L * Q * T := by unfold budget T Q; ring
  have hn : 2 * L * F.card ≤ budget K L := by
    unfold F
    rw [card_frame, hN]
    nlinarith only [Nat.mul_le_mul_right (8 * L * T) (Nat.card_divisors_le_self Q)]
  have hbp : budget K L < p := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt hb
  have hq : 2 * Q < p := by
    apply lt_of_le_of_lt _ hbp
    rw [hN]
    exact (Nat.mul_le_mul_right Q (by omega : 2 ≤ 8 * L)).trans (Nat.le_mul_of_pos_right _ hT)
  have ht : 2 * T < p := by
    apply lt_of_le_of_lt _ hbp
    rw [hN]
    exact Nat.mul_le_mul_right T ((by omega : 2 ≤ 8 * L).trans (Nat.le_mul_of_pos_right _ hQ))
  have hs : 4 * F.card ^ 2 ≤ p := by
    have h : 2 * F.card ≤ budget K L :=
      (Nat.mul_le_mul_right _ (show 2 ≤ 2 * L by omega)).trans hn
    rw [show 4 * F.card ^ 2 = (2 * F.card) ^ 2 by ring]
    exact (Nat.pow_le_pow_left h 2).trans hb.le
  obtain ⟨A, h₁, h₂, h₃⟩ := greedy hk hL hq ht hs
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h₁' : (p : ℝ) ≤ 2 * A.card := by exact_mod_cast h₁
  have h₂' : 2 * (A.card : ℝ) ≤ p + 2 * (F.card : ℝ) := by exact_mod_cast h₂
  have h₃' : (L : ℝ) * maxAffineError A K ≤ 24 * (p : ℝ) := by exact_mod_cast h₃
  have hn' : 2 * (L : ℝ) * F.card ≤ p := by exact_mod_cast hn.trans hbp.le
  refine ⟨A, ?_⟩
  rw [score, mul_max_of_nonneg _ _ (Nat.cast_nonneg L), max_le_iff]
  constructor
  · have h : (0 : ℝ) ≤ (A.card : ℝ) / p - 1 / 2 := by
      rw [sub_nonneg, le_div_iff₀ hp]
      linarith
    rw [abs_of_nonneg h]
    field_simp
    linarith [mul_le_mul_of_nonneg_left h₂' (Nat.cast_nonneg (α := ℝ) L)]
  · rwa [← mul_div_assoc, div_le_iff₀ hp]

/-- For fixed accuracy L the construction only costs exp(O_L(K)) field elements. -/
private lemma log_budget (L : ℕ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 0 < K → Real.log (↑(budget K L ^ 2 : ℕ)) ≤ C * K := by
  let c := Real.log 4 + 4
  have hc : 0 < c := by unfold c; positivity
  refine ⟨2 * (8 * (L : ℝ) ^ 2 + 1 + 4 * L * c), by positivity, fun K hk ↦ ?_⟩
  have h : Real.log (scale K L) ≤ (L : ℝ) * c * (K + 1 : ℕ) := by
    rw [scale, Nat.cast_pow, Real.log_pow, ← Chebyshev.psi_eq_log_lcmUpto, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (by positivity))
      (Nat.cast_nonneg L)
  have hq := scale_pos K L
  have hk' : (1 : ℝ) ≤ K := by exact_mod_cast hk
  unfold budget
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast at h ⊢
  linarith only [h, Real.log_le_self (Nat.cast_nonneg (α := ℝ) K),
    Real.log_le_self (show (0 : ℝ) ≤ 8 * L ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hk' (show (0 : ℝ) ≤ 8 * L ^ 2 + 2 * L * c by positivity)]

/-- Ma, Tang and Xu, arXiv:2605.13454, Proposition 3.1 (construction direction).
The proof below replaces the random majority step by greedy unions of tiles. -/
theorem green_90.variants.construction (K : Nat.Primes → ℕ+)
    (hK : (fun p ↦ (K p : ℝ)) =o[primesAtTop] (fun p ↦ Real.log (p : ℝ))) :
    AdmitsAlmostInvariantSets K := by
  have hmin (p : Nat.Primes) :
      ∃ A : Finset (ZMod p), ∀ B : Finset (ZMod p), score (K p) A ≤ score (K p) B := by
    let : Fact p.val.Prime := ⟨p.property⟩
    obtain ⟨A, _, hA⟩ := exists_min_image (univ : Finset (Finset (ZMod p)))
      (score (K p)) univ_nonempty
    exact ⟨A, fun B ↦ hA B (mem_univ _)⟩
  choose A hA using hmin
  have hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ p in primesAtTop, score (K p) (A p) < ε := by
    intro ε hε
    obtain ⟨L, hL⟩ := exists_nat_gt (24 / ε)
    have hl : (0 : ℝ) < L := lt_trans (by positivity) hL
    have hl' : 0 < L := by exact_mod_cast hl
    obtain ⟨C, hC, hlog⟩ := log_budget L hl'
    filter_upwards [isLittleO_iff.mp hK (show 0 < 1 / (2 * C) by positivity)] with p hp
    let : Fact p.val.Prime := ⟨p.property⟩
    have hp' : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
    simp only [Real.norm_eq_abs, abs_of_nonneg hp'.le,
      abs_of_nonneg (show 0 ≤ (K p : ℝ) by positivity)] at hp
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hp
    have hb : budget (K p) L ^ 2 < p.val := by
      have hk := (K p).property
      have hq := scale_pos (K p) L
      have hbp : 0 < budget (K p) L := by unfold budget; positivity
      have hpp : 0 < (p : ℝ) := by exact_mod_cast p.property.pos
      apply Nat.cast_lt (α := ℝ) |>.mp
      apply (Real.log_lt_log_iff (by positivity) hpp).mp
      refine (hlog (K p) hk).trans_lt ?_
      linarith
    obtain ⟨B, hB⟩ := finite_construction (K p).property hl' hb
    refine (hA p B).trans_lt ((mul_lt_mul_iff_right₀ hl).mp ?_)
    exact hB.trans_lt ((div_lt_iff₀ hε).mp hL)
  refine ⟨A, Metric.tendsto_nhds.mpr ?_, Metric.tendsto_nhds.mpr ?_⟩
  · intro ε hε
    filter_upwards [hs ε hε] with p hp
    rw [Real.dist_eq]
    exact (le_max_left _ _).trans_lt hp
  · intro ε hε
    filter_upwards [hs ε hε] with p hp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact (le_max_right _ _).trans_lt hp

end Green90Construction

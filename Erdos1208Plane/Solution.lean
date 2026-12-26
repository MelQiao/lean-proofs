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

/-
Adapted definitions and target from google-deepmind/formal-conjectures
d3dbc6f0a6e87ee69238d653b045db30ca5a6c63, FormalConjecturesForMathlib/Geometry/Metric.lean
and FormalConjectures/ErdosProblems/1208.lean. Standalone namespace and imports.
-/

/-
The proof uses Lee, Pohoata and Zhu, arXiv:2607.05374v1, Corollary 3(3).
The numerical estimates, dyadic scale, embedded grid, and application of
the sieve adapt JSP1012.lean and the planar distance identity in JSP1012/Defs.lean
by Qin Zhao (copyright 2026, Apache-2.0), commit 2d0d10be8137304330039c548106545db0ddd2e4
of Drag0ndddd1118/jsp-001012-formalization. See Solution/NOTICE for dependency credits.

Here we bound a distance fiber by two ordered pairs, handle the two size
regimes at the square-root scale, and pass through the extrema defining F.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Lattice.Nat
public import Solution.Tower
public import Solution.Sieve
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Erdős 1208, planar upper bound

Lee, Pohoata and Zhu, *The Minkowski grid has robustly many repeated distances*,
[arXiv:2607.05374v1](https://arxiv.org/abs/2607.05374v1), Corollary 3(3).
-/

@[expose] public section

open Filter
open scoped Asymptotics

namespace LPZPlane

variable {X : Type*} [MetricSpace X] in
/-- A set `A` in a metric space has *pairwise distinct distances* if any two pairs of distinct
points of `A` realising the same distance are equal as unordered pairs: whenever
`x, y, z, w ∈ A` with `x ≠ y`, `z ≠ w` and `dist x y = dist z w`, then `{x, y} = {z, w}`. -/
def PairwiseDistinctDistances (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
    x ≠ y → z ≠ w → dist x y = dist z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z)

/-- A finite set has distinct distances if equal distances between pairs of distinct points
determine the same unordered pair. -/
def HasDistinctDistances {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  PairwiseDistinctDistances (S : Set (EuclideanSpace ℝ (Fin d)))

/-- Largest cardinality of a distinct-distance subset of $P$. -/
noncomputable def maxDistinctDistanceSubset {d : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin d))) : ℕ :=
  sSup {m | ∃ S ⊆ P, HasDistinctDistances S ∧ S.card = m}

/-- Minimum, over all $n$-point sets in $\mathbb{R}^d$, of the largest cardinality of a
distinct-distance subset. -/
noncomputable def F (d n : ℕ) : ℕ :=
  sInf {m | ∃ P : Finset (EuclideanSpace ℝ (Fin d)), P.card = n ∧ maxDistinctDistanceSubset P = m}

open NumberField
open scoped NumberField

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A single distance can occur in at most the two orders of one pair. -/
lemma ordered_pairs_le_two {S : Finset Plane} (hs : HasDistinctDistances S)
    (T : Finset (Plane × Plane)) (ht : T ⊆ S.offDiag)
    (r : ℝ) (hr : ∀ p ∈ T, dist p.1 p.2 = r) : T.card ≤ 2 := by
  classical
  obtain h | ⟨p, hp⟩ := T.eq_empty_or_nonempty
  · simp [h]
  obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp (ht hp)
  have hsub : T ⊆ {p, p.swap} := by
    intro q hq
    obtain ⟨hx, hy, hxy⟩ := Finset.mem_offDiag.mp (ht hq)
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hs q.1 hx q.2 hy p.1 ha p.2 hb hxy hab ((hr q hq).trans (hr p hp).symm)
      with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl (Prod.ext h₁ h₂)
    · exact Or.inr (Prod.ext h₁ h₂)
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- A single finite configuration controls the minimum in the definition of `F`. -/
lemma F_le_of_witness {n : ℕ} {b : ℝ} (hb : 0 ≤ b) (S : Finset Plane) (hS : S.card = n)
    (h : ∀ A ⊆ S, HasDistinctDistances A → (A.card : ℝ) ≤ b) : (F 2 n : ℝ) ≤ b := by
  have hF : F 2 n ≤ maxDistinctDistanceSubset S :=
    Nat.sInf_le (s := {m | ∃ P : Finset Plane, P.card = n ∧ maxDistinctDistanceSubset P = m})
      ⟨S, hS, rfl⟩
  have hmax : maxDistinctDistanceSubset S ≤ ⌊b⌋₊ := by
    refine csSup_le ⟨0, ∅, Finset.empty_subset S, ?_, rfl⟩ ?_
    · intro x hx
      simp at hx
    · rintro _ ⟨A, hA, hd, rfl⟩
      exact Nat.le_floor (h A hA hd)
  exact (Nat.cast_le.mpr (hF.trans hmax)).trans (Nat.floor_le hb)

/-- Small sets are handled by the sieve threshold. In the other case the two
orientations contribute a factor of at most two after squaring. -/
lemma subset_bound {n Q a c : ℝ} {d : ℕ} (ha₀ : 0 ≤ a) (hn : 0 < n) (hd : 0 < d)
    (hlo : (10 * Q) ^ (2 * d) ≤ n) (hc : n ^ (2 * c) ≤ (2 : ℝ) ^ d)
    (hsieve : 2 * Q ^ d ≤ a → a ^ 2 * ((2 : ℝ) ^ d / n) ≤ 2) :
    a ≤ 2 * n ^ ((1 : ℝ) / 2 - c) := by
  have hs : a ^ 2 * ((2 : ℝ) ^ d / n) ≤ 2 := by
    by_cases h : 2 * Q ^ d ≤ a
    · exact hsieve h
    · have ha : a ≤ 2 * Q ^ d := le_of_not_ge h
      have h10 : (2 : ℝ) ≤ 10 ^ d := by
        exact le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
          (pow_le_pow_right₀ (by norm_num) hd)
      rw [← mul_div_assoc, div_le_iff₀ hn]
      calc a ^ 2 * (2 : ℝ) ^ d
          ≤ (2 * Q ^ d) ^ 2 * (2 : ℝ) ^ d :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 2) (by positivity)
        _ = 2 * (2 * (2 : ℝ) ^ d) * (Q ^ d) ^ 2 := by ring
        _ ≤ 2 * (10 ^ d * 10 ^ d) * (Q ^ d) ^ 2 := by
              gcongr
              norm_num
        _ = 2 * (10 * Q) ^ (2 * d) := by rw [mul_pow, mul_comm 2 d, pow_mul, pow_mul]; ring
        _ ≤ 2 * n := by gcongr
  have ha : a ^ 2 ≤ 2 * (n / n ^ (2 * c)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    rw [← mul_div_assoc, div_le_iff₀ hn] at hs
    exact (mul_le_mul_of_nonneg_left hc (sq_nonneg a)).trans hs
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast hn.le, show (1 / 2 - c) * (↑(2 : ℕ) : ℝ) =
    1 - 2 * c by push_cast; ring, Real.rpow_sub hn, Real.rpow_one]
  exact ha.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

/-- Squared Euclidean distance on `Plane`. -/
lemma dist_sq_eq_coords (x y : Plane) :
    dist x y ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Elementary constant check: `(1 / 34) * (5 / 3)^35 ≥ 2 * 255255`. -/
lemma const_sieve_ge : (2 * 255255 : ℝ) ≤ (1 / 34 : ℝ) * (5 / 3 : ℝ) ^ 35 := by
  norm_num

/-- Every prime `p ≡ 1 (mod 4)` satisfies `p ≥ 5` and `2p / (p + 1) ≥ 5 / 3`. -/
lemma ratio_ge_five_thirds {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) :
    (5 / 3 : ℝ) ≤ 2 * (p : ℝ) / ((p : ℝ) + 1) := by
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  have hp5' : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) + 1)]
  linarith

/-- For any base `B ≥ 2` and `n ≥ B^2`, there exists `i : ℕ` with
`B ^ (2 * 2^i) ≤ n < B ^ (4 * 2^i)`. -/
lemma exists_dyadic_band {B n : ℕ} (hB : 2 ≤ B) (hn : B ^ 2 ≤ n) :
    ∃ i : ℕ, B ^ (2 * 2 ^ i) ≤ n ∧ n < B ^ (4 * 2 ^ i) := by
  classical
  have hex : ∃ i : ℕ, n < B ^ (4 * 2 ^ i) := by
    refine ⟨n, ?_⟩
    calc n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ 2 ^ (4 * 2 ^ n) := Nat.pow_le_pow_right (by norm_num) (by
            have : n < 2 ^ n := Nat.lt_two_pow_self
            omega)
      _ ≤ B ^ (4 * 2 ^ n) := Nat.pow_le_pow_left hB _
  let i₀ := Nat.find hex
  have hi₀ : n < B ^ (4 * 2 ^ i₀) := Nat.find_spec hex
  cases h : i₀ with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · simpa using hn
    · simpa [h] using hi₀
  | succ j =>
    have hlt : j < i₀ := by omega
    have hmin : ¬ (n < B ^ (4 * 2 ^ j)) := Nat.find_min hex hlt
    have hle : B ^ (4 * 2 ^ j) ≤ n := Nat.le_of_not_lt hmin
    refine ⟨j + 1, ?_, ?_⟩
    · have heq : 2 * 2 ^ (j + 1) = 4 * 2 ^ j := by rw [pow_succ]; ring
      rwa [heq]
    · simpa [h] using hi₀

lemma single_le_prod_nat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, 1 ≤ f x) {a : α} (ha : a ∈ s) : f a ≤ ∏ x ∈ s, f x := by
  rw [← Finset.mul_prod_erase s f ha]
  have hpos : 0 < ∏ x ∈ s.erase a, f x :=
    Finset.prod_pos fun x hx => hf x (Finset.mem_of_mem_erase hx)
  exact Nat.le_mul_of_pos_right _ hpos

lemma prod_le_prod_nonneg {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a t))
    have hft : 0 ≤ ∏ x ∈ t, f x :=
      Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
          (fun x hx => hfg x (Finset.mem_insert_of_mem hx))) hft hga

/-- Lee, Pohoata and Zhu, Corollary 3(3), for the planar distinct-distance function. -/
theorem erdos_1208.variants.upper_bound_plane_lpz :
    ∃ δ : ℝ, 0 < δ ∧
      (fun n => (F 2 n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ ((1 : ℝ) / 2 - δ) := by
  classical
  obtain ⟨Qset, hQ_inf, hQ_prop, hTower⟩ := prop_tower_pow_two
  -- Keep `k` opaque so Lean never unfolds `Finset.univ : Finset (Fin 35)`
  have hk_exists : ∃ k : ℕ, 1 ≤ k ∧ (2 * 255255 : ℝ) ≤ (1 / 34 : ℝ) * (5 / 3 : ℝ) ^ k :=
    ⟨35, by norm_num, const_sieve_ge⟩
  obtain ⟨k, hk_pos, hk_bound⟩ := hk_exists
  -- Choose `k` distinct primes in `Qset`
  have hp_exists : ∃ p : Fin k → ℕ,
      (∀ r, p r ∈ Qset) ∧ (∀ r, (p r).Prime) ∧ (∀ r, p r % 4 = 1) ∧ Function.Injective p := by
    obtain ⟨Pfin, hPfin_sub, hPfin_card⟩ := hQ_inf.exists_subset_card_eq k
    let eFin : Fin k ≃ Pfin := Fintype.equivOfCardEq (by simp [hPfin_card])
    exact ⟨fun r => (eFin r).1,
      fun r => hPfin_sub (eFin r).2,
      fun r => (hQ_prop _ (hPfin_sub (eFin r).2)).1,
      fun r => (hQ_prop _ (hPfin_sub (eFin r).2)).2,
      fun a b hab => eFin.injective (Subtype.ext hab)⟩
  obtain ⟨p, hp_memQ, hp_prime, hp_mod4, hp_inj⟩ := hp_exists
  set Q : ℕ := ∏ r : Fin k, p r with hQ_def
  have hQ_ge_5 : 5 ≤ Q := by
    let r₀ : Fin k := ⟨0, hk_pos⟩
    have h0 : 5 ≤ p r₀ := by
      have := (hp_prime r₀).two_le
      have := hp_mod4 r₀
      omega
    exact h0.trans (single_le_prod_nat Finset.univ p (fun r _ => (hp_prime r).one_le)
      (Finset.mem_univ r₀))
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hprod_ge : (2 * 255255 : ℝ) ≤
      (1 / 34 : ℝ) * ∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1)) := by
    calc (2 * 255255 : ℝ)
        ≤ (1 / 34 : ℝ) * (5 / 3 : ℝ) ^ k := hk_bound
      _ = (1 / 34 : ℝ) * ∏ _r : Fin k, (5 / 3 : ℝ) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (1 / 34 : ℝ) * ∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left
              (prod_le_prod_nonneg Finset.univ (fun _ => (5 / 3 : ℝ))
                (fun r => 2 * (p r : ℝ) / ((p r : ℝ) + 1))
                (fun _ _ => by norm_num)
                (fun r _ => ratio_ge_five_thirds (hp_prime r) (hp_mod4 r)))
              (by norm_num)
  -- Define `M = (10 * Q)^4` and exponent `c = min (1/4) (log 2 / (2 * log M))`
  set B : ℕ := 10 * Q with hB_def
  have hB_ge_2 : 2 ≤ B := by omega
  set M : ℝ := (B : ℝ) ^ 4 with hM_def
  have hM_gt_1 : 1 < M := by
    have : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
    exact one_lt_pow₀ this (by norm_num)
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM_gt_1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := min (1 / 4 : ℝ) (Real.log 2 / (2 * Real.log M)) with hc_def
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hc_le_log : 2 * c ≤ Real.log 2 / Real.log M := by
    have h := min_le_right (1 / 4 : ℝ) (Real.log 2 / (2 * Real.log M))
    have : 2 * (Real.log 2 / (2 * Real.log M)) = Real.log 2 / Real.log M := by ring
    linarith
  refine ⟨c, hc_pos, ?_⟩
  apply Asymptotics.IsBigO.of_bound 2
  refine Filter.eventually_atTop.mpr ⟨B ^ 2, ?_⟩
  intro n hn
  have hn_ge_2 : 2 ≤ n := by
    have : 4 ≤ B ^ 2 := Nat.pow_le_pow_left hB_ge_2 2
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt_1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  -- Pick dyadic scale `i` with `d = 2^i` and `B^(2d) ≤ n < B^(4d)`
  obtain ⟨i, hlo_nat, hhi_nat⟩ := exists_dyadic_band hB_ge_2 hn
  set d : ℕ := 2 ^ i with hd_def
  have hd_pos : 0 < d := pow_pos (by norm_num) i
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hlo : (B : ℝ) ^ (2 * d) ≤ (n : ℝ) := by exact_mod_cast hlo_nat
  have hhi : (n : ℝ) < (B : ℝ) ^ (4 * d) := by exact_mod_cast hhi_nat
  have hhi_M : (n : ℝ) < M ^ d := by
    rwa [hM_def, ← pow_mul]
  -- Extract degree-`d` totally real field `K` from the tower
  obtain ⟨T⟩ := hTower i
  let K := T.K
  have hd_eq : Module.finrank ℚ K = d := T.finrank_eq
  -- Set `X = n^(1/(2d)) * √255255 ≥ 10 * Q ≥ Q`
  set X : ℝ := (n : ℝ) ^ ((1 : ℝ) / (2 * d)) * Real.sqrt 255255 with hX_def
  have hX_ge_B : (B : ℝ) ≤ X := by
    have h1 : (B : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * d)) := by
      calc (B : ℝ)
          = ((B : ℝ) ^ (2 * d)) ^ ((1 : ℝ) / (2 * d)) := by
              rw [← Real.rpow_natCast (B : ℝ) (2 * d), ← Real.rpow_mul (by positivity)]
              have hcancel : ((2 * d : ℕ) : ℝ) * ((1 : ℝ) / (2 * (d : ℝ))) = 1 := by
                push_cast; field_simp [hd_ne]
              rw [hcancel, Real.rpow_one]
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * d)) :=
              Real.rpow_le_rpow (by positivity) hlo (by positivity)
    have h2 : (1 : ℝ) ≤ Real.sqrt 255255 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    calc (B : ℝ) = (B : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * d)) * Real.sqrt 255255 :=
            mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hX_ge_Q : (Q : ℝ) ≤ X := by
    calc (Q : ℝ) ≤ (B : ℝ) := by rw [hB_def]; push_cast; linarith
      _ ≤ X := hX_ge_B
  have hX_sq : X ^ 2 = (n : ℝ) ^ ((1 : ℝ) / d) * 255255 := by
    rw [hX_def, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 255255),
      ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / (2 * d))) 2,
      ← Real.rpow_mul hn_pos.le]
    congr 2
    push_cast
    field_simp [hd_ne]
  -- Box size lower bound: `n ≤ |B_K(X)|^2`
  have hbox_card_sq : n ≤ ((minkowskiBox K X) ×ˢ (minkowskiBox K X)).card := by
    have hlow := minkowski_box_lower K (by positivity : 0 ≤ X)
    rw [hd_eq] at hlow
    have hsqrt_discr : Real.sqrt |(NumberField.discr K : ℝ)| ≤ (Real.sqrt 255255) ^ d := by
      have hsq : (Real.sqrt 255255) ^ d = Real.sqrt ((255255 : ℝ) ^ d) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast ((255255 : ℝ) ^ (1 / 2 : ℝ)) d,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 255255),
          ← Real.rpow_natCast (255255 : ℝ) d,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 255255)]
        congr 1; ring
      rw [hsq]
      exact Real.sqrt_le_sqrt T.discr_le
    have hXd : X ^ d = Real.sqrt (n : ℝ) * (Real.sqrt 255255) ^ d := by
      rw [hX_def, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / (2 * d))) d,
        ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow (n : ℝ)]
      congr 2
      field_simp [hd_ne]
    have hsqrt_n_le : Real.sqrt (n : ℝ) ≤ ((minkowskiBox K X).card : ℝ) := by
      have hpos : 0 < (Real.sqrt 255255) ^ d := pow_pos (Real.sqrt_pos.mpr (by norm_num)) d
      have hmul : Real.sqrt (n : ℝ) * (Real.sqrt 255255) ^ d ≤
          ((minkowskiBox K X).card : ℝ) * (Real.sqrt 255255) ^ d := by
        rw [← hXd]
        exact hlow.trans (mul_le_mul_of_nonneg_left hsqrt_discr (Nat.cast_nonneg _))
      exact le_of_mul_le_mul_right hmul hpos
    have hsq_real : (n : ℝ) ≤ ((minkowskiBox K X).card : ℝ) ^ 2 := by
      calc (n : ℝ) = Real.sqrt (n : ℝ) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
        _ ≤ ((minkowskiBox K X).card : ℝ) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_n_le 2
    rw [Finset.card_product, ← sq]
    exact_mod_cast hsq_real
  -- Choose an `n`-element subset `S_K ⊆ B_K(X)^2` and embed into `Plane` via one real place
  obtain ⟨S_K, hS_K_sub, hS_K_card⟩ := Finset.exists_subset_card_eq hbox_card_sq
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let σ₀ : K →+* ℝ := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w₀)
  let emb : (𝓞 K) × (𝓞 K) → Plane := fun ab => WithLp.toLp 2 ![σ₀ (ab.1 : K), σ₀ (ab.2 : K)]
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    have h0 := congrArg (fun x : Plane => x.ofLp 0) hab
    have h1 := congrArg (fun x : Plane => x.ofLp 1) hab
    simp [emb] at h0 h1
    exact Prod.ext (NumberField.RingOfIntegers.ext (σ₀.injective h0))
      (NumberField.RingOfIntegers.ext (σ₀.injective h1))
  let S : Finset Plane := S_K.image emb
  have hS_card : S.card = n := by rw [Finset.card_image_of_injective _ hemb_inj, hS_K_card]
  -- Enumerate the `d` completely split maximal ideals above each `p r`
  have hsplit_data : ∀ r : Fin k, ∃ (Pr : Fin d → Ideal (𝓞 K)),
      (∀ j, (Pr j).IsMaximal) ∧
      (∀ j, (p r : 𝓞 K) ∈ Pr j) ∧
      (Ideal.span {(p r : 𝓞 K)} = ∏ j : Fin d, Pr j) ∧
      (∀ j, Ideal.absNorm (Pr j) = p r) ∧
      Function.Injective Pr ∧
      (∀ j, Nonempty (ZMod (p r) ≃+* (𝓞 K ⧸ Pr j))) := by
    intro r
    obtain ⟨factors, hcard, hmem⟩ := T.split (p r) (hp_memQ r)
    obtain ⟨hspan, hnorm, hequiv, _⟩ :=
      split_prime_ideals_props (hp_prime r) factors (by rwa [hd_eq]) hmem
    let ef : Fin d ≃ factors := Fintype.equivOfCardEq (by simp [hcard, hd_def])
    let Pr : Fin d → Ideal (𝓞 K) := fun j => (ef j).1
    refine ⟨Pr, fun j => (hmem _ (ef j).2).1, fun j => (hmem _ (ef j).2).2, ?_,
      fun j => hnorm _ (ef j).2, fun a b hab => ef.injective (Subtype.ext hab),
      fun j => hequiv _ (ef j).2⟩
    rw [hspan, ← Finset.prod_coe_sort factors (fun x => x)]
    exact Fintype.prod_equiv ef.symm (fun x : factors => (x : Ideal (𝓞 K))) Pr
      (fun x => by simp [Pr])
  choose Pideal hP_max hP_mem hP_span hP_norm hP_inj hP_equiv_ne using hsplit_data
  let hP_equiv : ∀ r j, ZMod (p r) ≃+* (𝓞 K ⧸ Pideal r j) := fun r j => (hP_equiv_ne r j).some
  have h2d_ge : (n : ℝ) ^ (2 * c) ≤ (2 : ℝ) ^ d := by
    have hlog_lt : Real.log (n : ℝ) < (d : ℝ) * Real.log M := by
      have := Real.log_lt_log hn_pos hhi_M
      rwa [Real.log_pow] at this
    have hlog_le : 2 * c * Real.log (n : ℝ) ≤ (d : ℝ) * Real.log 2 := by
      calc 2 * c * Real.log (n : ℝ)
          ≤ (Real.log 2 / Real.log M) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_right hc_le_log (Real.log_nonneg hn_gt_1.le)
        _ ≤ (Real.log 2 / Real.log M) * ((d : ℝ) * Real.log M) :=
              mul_le_mul_of_nonneg_left hlog_lt.le (by positivity)
        _ = (d : ℝ) * Real.log 2 := by field_simp [hlogM_pos.ne']
    have hexp := Real.exp_le_exp.mpr hlog_le
    have hlhs_exp : Real.exp (2 * c * Real.log (n : ℝ)) = (n : ℝ) ^ (2 * c) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    have hrhs_exp : Real.exp ((d : ℝ) * Real.log 2) = (2 : ℝ) ^ d := by
      rw [← Real.rpow_natCast (2 : ℝ) d, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_comm]
    rwa [hlhs_exp, hrhs_exp] at hexp

  change ‖(F 2 n : ℝ)‖ ≤ 2 * ‖(n : ℝ) ^ ((1 : ℝ) / 2 - c)‖
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  apply F_le_of_witness (by positivity) S hS_card
  intro A' hA'S hFree
  let A : Finset ((𝓞 K) × (𝓞 K)) := S_K.filter (fun ab => emb ab ∈ A')
  have hA_sub : A ⊆ minkowskiBox K X ×ˢ minkowskiBox K X :=
    (Finset.filter_subset _ S_K).trans hS_K_sub
  have hA_card : A.card = A'.card := by
    have himg : A.image emb = A' := by
      ext y
      constructor
      · intro hy
        obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hab).2
      · intro hy
        obtain ⟨ab, habS, rfl⟩ := Finset.mem_image.mp (hA'S hy)
        exact Finset.mem_image.mpr ⟨ab, Finset.mem_filter.mpr ⟨habS, hy⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hemb_inj]
  rw [← hA_card]

  have hlo' : (10 * (Q : ℝ)) ^ (2 * d) ≤ (n : ℝ) := by simpa [hB_def] using hlo
  apply subset_bound (Nat.cast_nonneg _) hn_pos hd_pos hlo' h2d_ge
  intro hlarge
  obtain ⟨lam, hlam⟩ := lem_sieve hd_eq p hp_prime hp_mod4 hp_inj
    Pideal hP_max hP_mem hP_span hP_norm hP_inj hP_equiv
    (by simpa [hQ_def, Nat.cast_prod] using hX_ge_Q) A hA_sub
    (by simpa [hQ_def, Nat.cast_prod] using hlarge)
  let Tlam := A.offDiag.filter (fun ab => qDist ab = lam)
  have hbase_ge : (2 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / d) ≤
      (1 / 34 : ℝ) / X ^ 2 * ∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1)) := by
    have hlhs : (2 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / d) =
        (2 * 255255 : ℝ) / X ^ 2 := by
      rw [hX_sq]
      have : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / d) := Real.rpow_pos_of_pos hn_pos _
      field_simp [this.ne']
    rw [hlhs, show (1 / 34 : ℝ) / X ^ 2 * ∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1)) =
      ((1 / 34 : ℝ) * ∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1))) / X ^ 2 by ring]
    exact div_le_div_of_nonneg_right hprod_ge (sq_nonneg X)
  have hpow_ge : (2 : ℝ) ^ d / (n : ℝ) ≤
      ((1 / 34 : ℝ) / X ^ 2 * ∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1))) ^ d := by
    calc (2 : ℝ) ^ d / (n : ℝ)
        = ((2 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / d)) ^ d := by
            rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / d)) d,
              ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hd_ne, Real.rpow_one]
      _ ≤ ((1 / 34 : ℝ) / X ^ 2 * ∏ r : Fin k, (2 * (p r : ℝ) / ((p r : ℝ) + 1))) ^ d :=
            pow_le_pow_left₀ (by positivity) hbase_ge d
  have hTlam_ge : (A.card : ℝ) ^ 2 * ((2 : ℝ) ^ d / (n : ℝ)) ≤ (Tlam.card : ℝ) :=
    (mul_le_mul_of_nonneg_left hpow_ge (sq_nonneg _)).trans hlam
  let Timg : Finset (Plane × Plane) := Tlam.image (fun ab => (emb ab.1, emb ab.2))
  have hTimg_sub : Timg ⊆ A'.offDiag := by
    intro pq hpq
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hpq
    have h := Finset.mem_offDiag.mp (Finset.mem_filter.mp hab).1
    rw [Finset.mem_offDiag]
    exact ⟨(Finset.mem_filter.mp h.1).2, (Finset.mem_filter.mp h.2.1).2, hemb_inj.ne h.2.2⟩
  have hTimg_dist : ∀ pq ∈ Timg, dist pq.1 pq.2 = Real.sqrt (σ₀ (lam : K)) := by
    intro pq hpq
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hpq
    have hqeq : qDist ab = lam := (Finset.mem_filter.mp hab).2
    have hsq : dist (emb ab.1) (emb ab.2) ^ 2 = σ₀ (lam : K) := by
      rw [dist_sq_eq_coords, ← hqeq]
      simp [emb, qDist, map_add, map_sub, map_pow]
    rw [← hsq, Real.sqrt_sq dist_nonneg]

  have hemb2_inj : Function.Injective (fun ab : ((𝓞 K) × (𝓞 K)) × ((𝓞 K) × (𝓞 K)) =>
      (emb ab.1, emb ab.2)) :=
    fun _ _ h => Prod.ext (hemb_inj (congrArg Prod.fst h)) (hemb_inj (congrArg Prod.snd h))
  have hpairs := ordered_pairs_le_two hFree Timg hTimg_sub (Real.sqrt (σ₀ (lam : K))) hTimg_dist
  rw [show Timg.card = Tlam.card from Finset.card_image_of_injective _ hemb2_inj] at hpairs
  exact hTlam_ge.trans (by exact_mod_cast hpairs)

/-- The fixed saving rules out an exponent tending to one half. -/
theorem erdos_1208.variants.planar_exponent :
    ¬ ∃ o : ℕ → ℝ, o =o[atTop] (fun _ => (1 : ℝ)) ∧
      (fun n => (F 2 n : ℝ)) =ᶠ[atTop] fun n => (n : ℝ) ^ ((1 : ℝ) / 2 - o n) := by
  rintro ⟨o, ho, hF⟩
  obtain ⟨δ, hδ, hbound⟩ := erdos_1208.variants.upper_bound_plane_lpz
  obtain ⟨C, hC⟩ := hbound.bound
  have hhalf := half_pos hδ
  have hgrow : Tendsto (fun n : ℕ => (n : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop hhalf).comp tendsto_natCast_atTop_atTop
  -- Eventually n^(δ/2) exceeds C while |o n| is at most δ/2.
  suffices h : ∀ᶠ _ : ℕ in atTop, False from h.exists.choose_spec
  filter_upwards [eventually_ge_atTop (1 : ℕ), hC, ho.bound hhalf, hF,
    hgrow.eventually (eventually_gt_atTop C)] with n hn hnC hno hnF hlarge
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one h1
  rw [norm_one, mul_one, Real.norm_eq_abs] at hno
  rw [hnF, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hnC
  apply hnC.not_gt
  calc
    C * (n : ℝ) ^ ((1 : ℝ) / 2 - δ)
        < (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ ((1 : ℝ) / 2 - δ) :=
          mul_lt_mul_of_pos_right hlarge (Real.rpow_pos_of_pos hnpos _)
    _ = (n : ℝ) ^ (δ / 2 + ((1 : ℝ) / 2 - δ)) := (Real.rpow_add hnpos _ _).symm
    _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - o n) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith [(le_abs_self (o n)).trans hno])

end LPZPlane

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

public import Mathlib

/-!
# An exponential codimension bound for Green's Problem 89

Definitions and statement adapted from `FormalConjectures/GreensOpenProblems/89.lean`
and `FormalConjecturesForMathlib/Data/ZMod/Fp.lean` in google-deepmind/formal-conjectures
at revision `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`.

Ben Green credits the bound to Freddie Manners in *100 Open Problems*,
[Problem 89](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=42).
See also Green and Sanders, [Fourier uniformity on subspaces](https://arxiv.org/abs/1510.08739).
-/

@[expose] public section

namespace Green89Exponential

/-- `𝔽 p n` is the vector space `(Z/pZ)^n`. When `p` is prime, this is $\mathbb{F}_p^n$. -/
abbrev 𝔽 (p n : ℕ) := Fin n → ZMod p

/-- `𝔽₂ n` is the vector space $\mathbb{F}_2^n$. -/
abbrev 𝔽₂ (n : ℕ) := 𝔽 2 n

variable {n : ℕ}

/-- The proportion of the points of the linear subspace $V$ that lie in $A$. -/
noncomputable def subspaceDensity (A : Set (𝔽₂ n)) (V : Submodule (ZMod 2) (𝔽₂ n)) : ℝ :=
  ((V : Set (𝔽₂ n)) ∩ A).ncard / ((V : Set (𝔽₂ n)).ncard : ℝ)

/-- Restricting to any hyperplane of $V$ changes the density by at most $\varepsilon$. -/
def IsCodimOneStable (A : Set (𝔽₂ n)) (V : Submodule (ZMod 2) (𝔽₂ n)) (ε : ℝ) : Prop :=
  ∀ W ≤ V, Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V →
    |subspaceDensity A V - subspaceDensity A W| ≤ ε

/-- A codimension budget $B$ works in every ambient dimension $n>B$. -/
def IsCodimBound (ε B : ℝ) : Prop :=
  ∀ (n : ℕ), B < n → ∀ A : Set (𝔽₂ n), ∃ V : Submodule (ZMod 2) (𝔽₂ n),
    0 < Module.finrank (ZMod 2) V ∧
      ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ) ≤ B ∧ IsCodimOneStable A V ε

/-!
## Splitting a binary space into two cosets

Work with the density multiplied by an integer `q`, so the possible integer parts
range from `0` to `q`.
-/

local notation "Space " n:max => Submodule (ZMod 2) (𝔽₂ n)

local notation "dim " V:max => Module.finrank (ZMod 2) V

private noncomputable def mass (A : Set (𝔽₂ n)) (q : ℕ) (x : 𝔽₂ n) (V : Space n) : ℝ :=
  q * subspaceDensity {u | x + u ∈ A} V

variable {A : Set (𝔽₂ n)} {q : ℕ} {S T U V : Space n}

private theorem mass_zero (A : Set (𝔽₂ n)) (q : ℕ) (V : Space n) :
    mass A q 0 V = q * subspaceDensity A V := by
  simp [mass]

private theorem mass_bounds (A : Set (𝔽₂ n)) (q : ℕ) (x : 𝔽₂ n) (V : Space n) :
    0 ≤ mass A q x V ∧ mass A q x V ≤ q := by
  unfold mass subspaceDensity
  constructor
  · positivity
  · apply mul_le_of_le_one_right (by positivity)
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast Set.ncard_inter_le_ncard_left _ _

private theorem mass_of_mem (A : Set (𝔽₂ n)) (q : ℕ) {x : 𝔽₂ n} (hx : x ∈ V) :
    mass A q x V = mass A q 0 V := by
  rw [mass_zero]
  unfold mass subspaceDensity
  congr 3
  apply Set.ncard_congr (fun u _ ↦ x + u)
  · exact fun u hu ↦ ⟨V.add_mem hx hu.1, hu.2⟩
  · exact fun _ _ _ _ h ↦ add_left_cancel h
  · intro u hu
    refine ⟨u - x, ⟨V.sub_mem hu.1 hx, ?_⟩, add_sub_cancel _ _⟩
    change x + (u - x) ∈ A
    simpa using hu.2

private theorem card_space (V : Space n) : (V : Set (𝔽₂ n)).ncard = 2 ^ dim V := by
  change Nat.card V = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]

private theorem mass_split (A : Set (𝔽₂ n)) (q : ℕ) (x : 𝔽₂ n) (h : U ≤ V)
    (hd : dim U + 1 = dim V) {y : 𝔽₂ n} (hy : y ∈ V) (hy' : y ∉ U) :
    mass A q x U + mass A q (x + y) U = 2 * mass A q x V := by
  let f := fun z : 𝔽₂ n ↦ y + z
  have hinj : Function.Injective f := fun _ _ h ↦ add_left_cancel h
  have hdis : Disjoint (U : Set (𝔽₂ n)) (f '' (U : Set (𝔽₂ n))) := by
    rw [Set.disjoint_left]
    rintro _ hu ⟨z, hz, rfl⟩
    exact hy' ((U.add_mem_iff_left hz).mp hu)
  have hunion : (U : Set (𝔽₂ n)) ∪ f '' (U : Set (𝔽₂ n)) = (V : Set (𝔽₂ n)) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ (hz | ⟨z, hz, rfl⟩)
      · exact h hz
      · exact V.add_mem hy (h hz)
    · rw [Set.ncard_union_eq hdis, Set.ncard_image_of_injective _ hinj, card_space,
        card_space, ← hd, pow_succ, mul_two]
  have hnum :
      ((V : Set (𝔽₂ n)) ∩ {z | x + z ∈ A}).ncard =
        ((U : Set (𝔽₂ n)) ∩ {z | x + z ∈ A}).ncard +
          ((U : Set (𝔽₂ n)) ∩ {z | x + y + z ∈ A}).ncard := by
    have himg : f '' (U : Set (𝔽₂ n)) ∩ {z | x + z ∈ A} =
        f '' ((U : Set (𝔽₂ n)) ∩ {z | x + y + z ∈ A}) := by
      ext z
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, ha⟩
        exact ⟨w, ⟨hw, by simpa [add_assoc, f] using ha⟩, rfl⟩
      · rintro ⟨w, ⟨hw, ha⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, by simpa [add_assoc, f] using ha⟩
    rw [← hunion, Set.union_inter_distrib_right, Set.ncard_union_eq
        (hdis.mono Set.inter_subset_left Set.inter_subset_left), himg,
        Set.ncard_image_of_injective _ hinj]
  unfold mass subspaceDensity
  rw [hnum, card_space, card_space, ← hd, pow_succ]
  push_cast
  field_simp

/-- Some coset of the prescribed direction has at least the initial density.
Split off one dimension at a time, retaining the denser half. -/
private theorem exists_large_shift (A : Set (𝔽₂ n)) (q : ℕ)
    {V : Space n} (h : V ≤ T) (ht : T ≤ S) {x : 𝔽₂ n} (hx : x ∈ S) :
    ∃ y ∈ S, mass A q x T ≤ mass A q y V := by
  by_cases htv : T ≤ V
  · exact ⟨x, hx, by rw [le_antisymm htv h]⟩
  obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp
    (show ¬ (T : Set (𝔽₂ n)) ⊆ V from htv)
  let W := V ⊔ Submodule.span (ZMod 2) {z}
  have hw : W ≤ T := sup_le h ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)
  have hvw : V ≤ W := le_sup_left
  have hzW : z ∈ W := Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)
  have hd : dim W = dim V + 1 := Submodule.finrank_sup_span_singleton hz'
  obtain ⟨u, hu, hu'⟩ := exists_large_shift A q hw ht hx
  have he := mass_split A q u hvw hd.symm hzW hz'
  rcases le_total (mass A q u V) (mass A q (u + z) V) with hle | hle
  · exact ⟨u + z, S.add_mem hu (ht hz), by linarith⟩
  · exact ⟨u, hu, by linarith⟩
termination_by dim T - dim V
decreasing_by
  rw [hd]
  have := Submodule.finrank_mono hw
  omega

/-- Adjoining a point to a binary space averages its density with that of the
corresponding coset. This also holds when the point already lies in the space. -/
private theorem enlarge (A : Set (𝔽₂ n)) (q : ℕ) (h : V ≤ S) {y : 𝔽₂ n} (hy : y ∈ S) :
    ∃ U ≤ S, V ≤ U ∧ mass A q 0 V + mass A q y V = 2 * mass A q 0 U := by
  by_cases hy' : y ∈ V
  · exact ⟨V, h, le_rfl, by rw [mass_of_mem A q hy', two_mul]⟩
  refine ⟨V ⊔ Submodule.span (ZMod 2) {y},
    sup_le h ((Submodule.span_singleton_le_iff_mem _ _).mpr hy), le_sup_left, ?_⟩
  simpa only [zero_add] using mass_split A q 0 le_sup_left
    (Submodule.finrank_sup_span_singleton hy').symm
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)) hy'

/-!
## Finding a coset with little room for a density increase

If a competing coset anywhere in `S` has scaled density more than one unit
higher and costs at most `B` more dimensions, move to it. At most `q` moves
are possible. The upper bound at termination applies to all directions of
sufficient dimension, including the linear hyperplanes used below.
-/

private theorem high_coset (A : Set (𝔽₂ n)) (q B : ℕ)
    {U : Space n} (h : U ≤ S) {x : 𝔽₂ n} (hx : x ∈ S) :
    ∃ (i : Fin (q + 1)) (T : Space n), T ≤ S ∧
      dim U ≤ dim T + (q - ⌊mass A q x U⌋₊) * B ∧
      (∃ y ∈ S, (i.val : ℝ) ≤ mass A q y T) ∧
      ∀ W ≤ S, dim T ≤ dim W + B → ∀ z ∈ S, mass A q z W ≤ i.val + 2 := by
  have hq (z : 𝔽₂ n) (W : Space n) : ⌊mass A q z W⌋₊ ≤ q := by
    simpa using Nat.floor_mono (mass_bounds A q z W).2
  by_cases hstep : ∃ W ≤ S, dim U ≤ dim W + B ∧
      ∃ z ∈ S, mass A q x U + 1 < mass A q z W
  · obtain ⟨W, hw, hd, z, hz, hz'⟩ := hstep
    have hinc : ⌊mass A q x U⌋₊ < ⌊mass A q z W⌋₊ := by
      apply Nat.le_floor
      push_cast
      linarith [(Nat.floor_le (mass_bounds A q x U).1)]
    have hlim := hq z W
    obtain ⟨i, T, ht, hdim, hy, hmax⟩ := high_coset A q B hw hz
    refine ⟨i, T, ht, ?_, hy, hmax⟩
    have hmul := Nat.mul_le_mul_right B
      (show q - ⌊mass A q z W⌋₊ + 1 ≤ q - ⌊mass A q x U⌋₊ by omega)
    rw [Nat.add_mul, one_mul] at hmul
    omega
  · refine ⟨⟨⌊mass A q x U⌋₊, Nat.lt_succ_of_le (hq x U)⟩, U, h,
      Nat.le_add_right _ _, ⟨x, hx, Nat.floor_le (mass_bounds A q x U).1⟩, ?_⟩
    intro W hw hd z hz
    have hmax : mass A q z W ≤ mass A q x U + 1 :=
      le_of_not_gt fun hg ↦ hstep ⟨W, hw, hd, z, hz, hg⟩
    dsimp only
    linarith [Nat.lt_floor_add_one (mass A q x U)]
termination_by q - ⌊mass A q x U⌋₊
decreasing_by omega

/-- A lower bound on the whole space and an upper bound on both halves give
the required two-sided control for every linear hyperplane. -/
private theorem variation_le {a e : ℝ} (h : V ≤ S)
    (hlow : a ≤ mass A q 0 V + e)
    (hhigh : ∀ W ≤ V, dim W + 1 = dim V → ∀ z ∈ S, mass A q z W ≤ a + 2) :
    ∀ W ≤ V, dim W + 1 = dim V → |mass A q 0 V - mass A q 0 W| ≤ e + 2 := by
  intro W hw hd
  have hne : ¬ V ≤ W := by
    intro hv
    have := Submodule.finrank_mono hv
    omega
  obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp (show ¬ (V : Set (𝔽₂ n)) ⊆ W from hne)
  have he := mass_split A q 0 hw hd hz hz'
  rw [zero_add] at he
  rw [abs_le]
  constructor
  · linarith [hhigh W hw hd 0 S.zero_mem]
  · linarith [hhigh W hw hd z (h hz)]

/-!
## Repeatedly improving the approximation

Assign each possible integer part `i` a quota `b i` of improvements. We obtain
one index and a linear space for which the density deficit from that index is
at most `q - b i + 1`, with a corresponding variation bound. Initially the
zero quota is trivial. For an index supplied by `high_coset`, decrease its quota
by one and recurse in the direction of that coset. If the same index returns,
adjoin a dense translate to halve the deficit. Otherwise the returned index
already satisfies its original quota.

If the recursive step costs less than `B` dimensions, every hyperplane of
the resulting space still lies within the range of the coset upper bound.
Finding the coset costs at most `q * B` dimensions, so the total cost is
less than `(q + 1) * B`.
-/

private def Approx (A : Set (𝔽₂ n)) (q : ℕ) (V : Space n) (i : Fin (q + 1)) (e : ℝ) : Prop :=
  (i.val : ℝ) ≤ mass A q 0 V + e ∧
    ∀ W ≤ V, dim W + 1 = dim V → |mass A q 0 V - mass A q 0 W| ≤ e + 2

private theorem approx_zero (A : Set (𝔽₂ n)) (S : Space n) (i : Fin (q + 1)) :
    Approx A q S i (q + 1) := by
  have hi : (i.val : ℝ) ≤ q := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  obtain ⟨hmin, hmax⟩ := mass_bounds A q 0 S
  refine ⟨by linarith, ?_⟩
  intro W _ _
  obtain ⟨hl, hu⟩ := mass_bounds A q 0 W
  rw [abs_le]
  constructor <;> linarith

private theorem improve {B : ℕ} {i : Fin (q + 1)} {e d : ℝ}
    (ht : T ≤ S) (h : V ≤ T) (hr : dim T + 1 ≤ dim V + B)
    (hy : ∃ y ∈ S, (i.val : ℝ) ≤ mass A q y T)
    (hmax : ∀ W ≤ S, dim T ≤ dim W + B → ∀ z ∈ S, mass A q z W ≤ i.val + 2)
    (ha : Approx A q V i e) (he : e ≤ 2 * d) :
    ∃ U ≤ S, V ≤ U ∧ Approx A q U i d := by
  obtain ⟨y, hy, hy'⟩ := hy
  obtain ⟨z, hz, hz'⟩ := exists_large_shift A q h ht hy
  obtain ⟨U, hu, hv, hu'⟩ := enlarge A q (h.trans ht) hz
  have hlow : (i.val : ℝ) ≤ mass A q 0 U + d := by linarith [ha.1]
  refine ⟨U, hu, hv, hlow, variation_le hu hlow ?_⟩
  intro W hw hd
  have := Submodule.finrank_mono hv
  exact hmax W (hw.trans hu) (by omega)

private theorem approx_exists (A : Set (𝔽₂ n)) (q : ℕ) (S : Space n)
    (b : Fin (q + 1) → ℕ) :
    ∃ (i : Fin (q + 1)) (V : Space n), V ≤ S ∧
      dim S + 1 ≤ dim V + (q + 1) ^ (∑ j, b j) ∧
      Approx A q V i (((q - b i : ℕ) : ℝ) + 1) := by
  let B := (q + 1) ^ ((∑ j, b j) - 1)
  obtain ⟨i, T, ht, hcost, hy, hmax⟩ := high_coset A q B (le_refl S) S.zero_mem
  by_cases hi : b i = 0
  · refine ⟨i, S, le_rfl, Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _, ?_⟩
    simpa [hi] using approx_zero A S i
  let c := Function.update b i (b i - 1)
  have hc : (∑ j, c j) + 1 = ∑ j, b j := by
    have hsum := Finset.sum_update_of_mem (Finset.mem_univ i) b (b i)
    rw [Function.update_eq_self] at hsum
    unfold c
    rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
    omega
  obtain ⟨j, V, hv, hdim, ha⟩ := approx_exists A q T c
  have hB : B = (q + 1) ^ (∑ j, c j) := by simp [B, ← hc]
  rw [← hB] at hdim
  have hd : dim S + 1 ≤ dim V + (q + 1) ^ (∑ j, b j) := by
    rw [← hc, pow_succ, ← hB, Nat.mul_comm B, Nat.add_mul, one_mul]
    have := Nat.mul_le_mul_right B (Nat.sub_le q ⌊mass A q 0 S⌋₊)
    omega
  by_cases hij : j = i
  · subst j
    have he : ((q - c i : ℕ) : ℝ) + 1 ≤ 2 * (((q - b i : ℕ) : ℝ) + 1) := by
      have : q - c i ≤ q - b i + 1 := by
        simp only [c, Function.update_self]
        omega
      have hr : ((q - c i : ℕ) : ℝ) ≤ ((q - b i : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith [Nat.cast_nonneg (α := ℝ) (q - b i)]
    obtain ⟨U, hu, hle, hu'⟩ := improve ht hv hdim hy hmax ha he
    exact ⟨i, U, hu, hd.trans (Nat.add_le_add_right (Submodule.finrank_mono hle) _), hu'⟩
  · refine ⟨j, V, hv.trans ht, hd, ?_⟩
    simpa only [c, Function.update_of_ne hij] using ha
termination_by ∑ j, b j
decreasing_by exact Nat.lt_of_succ_le hc.le

/-- Apply the same quota in all bins. The final scaled deficit is at most one
and the variation is at most three. -/
private theorem find_stable (A : Set (𝔽₂ n)) (q : ℕ) {ε : ℝ} (hq : 3 ≤ q * ε) :
    ∃ V : Space n, n + 1 ≤ dim V + (q + 1) ^ ((q + 1) * q) ∧ IsCodimOneStable A V ε := by
  obtain ⟨i, V, _, hdim, ha⟩ := approx_exists A q ⊤ (fun _ ↦ q)
  refine ⟨V, ?_, ?_⟩
  · simpa [𝔽₂, 𝔽] using hdim
  · intro W hw hd
    have hv := ha.2 W hw hd
    simp only [Nat.sub_self, Nat.cast_zero, zero_add, mass_zero, ← mul_sub,
      abs_mul, Nat.abs_cast] at hv
    have hp : (0 : ℝ) < q := by
      by_contra! h
      have : (q : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg q)
      norm_num [this] at hq
    exact le_of_mul_le_mul_left (hv.trans (by linarith)) hp

private theorem budget {t : ℝ} (hq : (q : ℝ) + 1 ≤ 5 * t) :
    (((q + 1) ^ ((q + 1) * q) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (125 * t ^ 3) := by
  have hbase : ((q + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (q + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := q + 1)).le
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (by positivity) hbase _).trans ?_
  rw [← pow_mul, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  calc
    _ ≤ (q + 1 : ℝ) ^ 3 := by nlinarith [sq_nonneg (q + 1 : ℝ)]
    _ ≤ (5 * t) ^ 3 := pow_le_pow_left₀ (by positivity) hq _
    _ = _ := by ring

/-- Manners' exponential bound for the codimension of a stable linear subspace. -/
theorem green_89.variants.exponential :
    ∃ C > (0 : ℝ), ∃ k : ℕ, 0 < k ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      IsCodimBound ε ((2 : ℝ) ^ (C * ε⁻¹ ^ k)) := by
  refine ⟨125, by norm_num, 3, by norm_num, ?_⟩
  intro ε hε n hn A
  obtain ⟨hpos, hlt⟩ := hε
  let q := ⌈3 * ε⁻¹⌉₊
  have hq : 3 ≤ q * ε := by
    rw [← div_le_iff₀ hpos, div_eq_mul_inv]
    exact Nat.le_ceil _
  have ht : 1 ≤ ε⁻¹ := (one_le_inv₀ hpos).mpr hlt.le
  have hle : (q : ℝ) + 1 ≤ 5 * ε⁻¹ := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 3 * ε⁻¹ by positivity)
    unfold q
    linarith
  obtain ⟨V, hdim, hv⟩ := find_stable A q hq
  have hb := budget hle
  have hsmall : (q + 1) ^ ((q + 1) * q) < n := by exact_mod_cast hb.trans_lt hn
  refine ⟨V, by omega, ?_, hv⟩
  exact le_trans (by exact_mod_cast (show n - dim V ≤ (q + 1) ^ ((q + 1) * q) by omega)) hb

end Green89Exponential

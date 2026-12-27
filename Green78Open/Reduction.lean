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

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Tactic.Linarith

/-!
# Reduction of Green 78 to the small-set Brunn–Minkowski estimate

Adapted from FormalConjectures/GreensOpenProblems/78.lean at
685248b9d6c7d694d8f07fa39723ebd7d4c32768 and Jing, Tran and Zhang,
[Section 10](https://arxiv.org/pdf/2304.09619).

Theorem 10.3 is an explicit input to `green_78_of_bm`. Its strict comparison
of measures requires a parameter greater than one for equal sets. We take two.
Inner regularity extends the compact bound to measurable sets with no loss.

The final theorem instead takes two inputs. `CompactGap` is a weaker form of
Fact 10.1. `ModelStep` packages the missing construction of a real coordinate
on a subgroup of the ultrapower, with measurable interval approximations.
The construction of this coordinate and the gap are not proved here.
-/

@[expose] public section

open MeasureTheory Pointwise Filter Topology

namespace Green78Open

/-- The rotation group $SO(3)$, as the group of real $3 \times 3$ orthogonal matrices of
determinant $1$, with the subspace topology from the matrices. -/
abbrev SO3 := ↥(Matrix.specialOrthogonalGroup (Fin 3) ℝ)

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- Orthogonality and the determinant condition cut out a closed set in a Polish space. -/
theorem so3_polish : PolishSpace SO3 := by
  let : PolishSpace Mat :=
    inferInstanceAs (PolishSpace (Fin 3 → Fin 3 → ℝ))
  let S : Set Mat := {M | M * M.transpose = 1} ∩ {M | M.det = 1}
  have hS : IsClosed S :=
    (isClosed_eq (continuous_id.mul continuous_id.matrix_transpose) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  have heq : (↑(Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Set Mat) = S := by
    ext M
    exact Matrix.mem_specialOrthogonalGroup_iff.trans
      (and_congr (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ) Iff.rfl)
  rw [← heq] at hS
  exact hS.polishSpace
attribute [local instance] so3_polish

variable (μ : Measure SO3) [IsProbabilityMeasure μ]

/-- For ε ≥ 3 a single left translate suffices, without a smallness restriction. -/
theorem bound_of_three_le [μ.IsMulLeftInvariant] {ε : ℝ} (hε : 3 ≤ ε) (A : Set SO3) :
    (4 - ε) * μ.real A ≤ μ.real (A * A) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  calc
    _ ≤ 1 * μ.real A := mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
    _ = μ.real (a • A) := by simp [Measure.real, measure_smul]
    _ ≤ _ := measureReal_mono (Set.smul_set_subset_mul ha)

/-- Extend a uniform compact-set doubling estimate by inner regularity. -/
theorem measurable_of_compact {c δ : ℝ} (hc : 0 < c)
    (h : ∀ K : Set SO3, IsCompact K → 0 < μ.real K → μ.real K < δ →
      c * μ.real K ≤ μ.real (K * K))
    {A : Set SO3} (hA : MeasurableSet A) (hδ : μ.real A < δ) :
    c * μ.real A ≤ μ.real (A * A) := by
  by_contra! hbad
  have h₀ : 0 ≤ μ.real (A * A) / c := div_nonneg measureReal_nonneg hc.le
  have hr : μ.real (A * A) / c < μ.real A := (div_lt_iff₀' hc).mpr hbad
  obtain ⟨K, hKA, hK, hlt⟩ := hA.exists_lt_isCompact
    ((ENNReal.ofReal_lt_iff_lt_toReal h₀ (measure_ne_top μ A)).mpr hr)
  have hk : μ.real (A * A) / c < μ.real K :=
    (ENNReal.ofReal_lt_iff_lt_toReal h₀ (measure_ne_top μ K)).mp hlt
  exact ((div_lt_iff₀' hc).mp hk).not_ge <|
    (h K hK (h₀.trans_lt hk) ((measureReal_mono hKA).trans_lt hδ)).trans
      (measureReal_mono (Set.mul_subset_mul hKA hKA))

/-- The two-set estimate in Theorem 10.3, restricted to SO(3). -/
def SmallSetBM (ν : Measure SO3) : Prop :=
  ∀ θ N : ℝ, 0 < θ → 0 < N → ∃ δ : ℝ, 0 < δ ∧ ∀ A B : Set SO3,
    MeasurableSet A → MeasurableSet B → MeasurableSet (A * B) →
    0 < ν.real A → 0 < ν.real B → ν.real A < δ → ν.real B < δ →
    ν.real A / N < ν.real B → ν.real B < N * ν.real A →
    ν.real A ^ ((1 : ℝ) / 2 + θ) + ν.real B ^ ((1 : ℝ) / 2 + θ) <
      ν.real (A * B) ^ ((1 : ℝ) / 2 + θ)

/-- The diagonal exponent tends to four as the perturbation decreases to zero. -/
theorem exists_exponent (ε : ℝ) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ 4 - ε < (2 : ℝ) ^ ((1 : ℝ) / 2 + θ)⁻¹ := by
  have hc : ContinuousAt (fun θ : ℝ => (2 : ℝ) ^ ((1 : ℝ) / 2 + θ)⁻¹) 0 :=
    (Real.continuous_const_rpow (a := 2)).continuousAt.comp
      ((continuousAt_const.add continuousAt_id).inv₀ (by norm_num))
  have h : 4 - ε < (2 : ℝ) ^ ((1 : ℝ) / 2 + 0)⁻¹ := by
    rw [show ((1 : ℝ) / 2 + 0)⁻¹ = 2 by norm_num, Real.rpow_two]
    linarith
  exact ((show ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ from self_mem_nhdsWithin).and
    (hc.continuousWithinAt.tendsto.eventually_const_lt h)).exists

/-- Diagonal specialization followed by compact approximation, Theorem 10.4. -/
theorem green_78_of_bm (μ : Measure SO3) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (hBM : SmallSetBM μ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set SO3, IsOpen A → μ.real A < δ →
      (4 - ε) * μ.real A ≤ μ.real (A * A) := by
  intro ε hε
  by_cases hlarge : 3 ≤ ε
  · exact ⟨1, zero_lt_one, fun A _ _ => bound_of_three_le μ hlarge A⟩
  obtain ⟨θ, hθ, hnum⟩ := exists_exponent ε hε
  obtain ⟨δ, hδ, h⟩ := hBM θ 2 hθ (by norm_num)
  let p := (1 : ℝ) / 2 + θ
  have hp : 0 < p := by unfold p; linarith
  refine ⟨δ, hδ, fun A hA hsmall => ?_⟩
  refine (mul_le_mul_of_nonneg_right hnum.le measureReal_nonneg).trans ?_
  apply measurable_of_compact μ (by positivity) _ hA.measurableSet hsmall
  intro K hK hpos hk
  have hm := hK.isClosed.measurableSet
  have hprod : 2 * μ.real K ^ p < μ.real (K * K) ^ p := by
    rw [two_mul]
    exact h K K hm hm (hK.mul hK).isClosed.measurableSet hpos hpos hk hk
      (by linarith) (by linarith)
  have hpow := Real.rpow_le_rpow (by positivity) hprod.le (inv_pos.mpr hp).le
  rwa [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hpos.le p),
    Real.rpow_rpow_inv hpos.le hp.ne', Real.rpow_rpow_inv measureReal_nonneg hp.ne'] at hpow

/-- Mathlib's fixed nonprincipal ultrafilter on the natural numbers. -/
noncomputable abbrev U : Filter ℕ := (hyperfilter ℕ).toFilter
abbrev UltraSO3 := Germ U SO3

/-- An internal subset consists of classes whose representatives belong to D
on an ultrafilter-large set of indices. -/
def internal (D : ℕ → Set SO3) : Set UltraSO3 :=
  {g | ∃ x : ℕ → SO3, (x : UltraSO3) = g ∧ ∀ᶠ n in U, x n ∈ D n}

theorem internal_mono_iff (D E : ℕ → Set SO3) :
    internal D ⊆ internal E ↔ ∀ᶠ n in U, D n ⊆ E n := by
  constructor
  · intro h
    by_contra hbad
    have hbad' : ∀ᶠ n in U, ¬ D n ⊆ E n := Ultrafilter.eventually_not.mpr hbad
    have hex : ∀ n, ¬ D n ⊆ E n → ∃ x : SO3, x ∈ D n ∧ x ∉ E n :=
      fun _ h => Set.not_subset.mp h
    choose! x hx using hex
    obtain ⟨y, heq, hy⟩ := h ⟨x, rfl, hbad'.mono fun n hn => (hx n hn).1⟩
    obtain ⟨n, hne, hmem, hyx⟩ := (hbad'.and (hy.and (Germ.coe_eq.mp heq))).exists
    exact (hx n hne).2 (hyx ▸ hmem)
  · rintro h _ ⟨x, rfl, hx⟩
    exact ⟨x, rfl, (hx.and h).mono fun _ hn => hn.2 hn.1⟩

theorem internal_mul (D E : ℕ → Set SO3) :
    internal (fun n => D n * E n) = internal D * internal E := by
  ext g
  constructor
  · rintro ⟨x, rfl, hx⟩
    have hex : ∀ n, x n ∈ D n * E n →
        ∃ y z : SO3, y ∈ D n ∧ z ∈ E n ∧ y * z = x n := by
      intro n hn
      obtain ⟨y, hy, z, hz, heq⟩ := hn
      exact ⟨y, z, hy, hz, heq⟩
    choose! y z hyz using hex
    exact ⟨y, ⟨y, rfl, hx.mono fun n hn => (hyz n hn).1⟩,
      z, ⟨z, rfl, hx.mono fun n hn => (hyz n hn).2.1⟩,
      (Germ.coe_eq (f := y * z)).mpr (hx.mono fun n hn => (hyz n hn).2.2)⟩
  · rintro ⟨_, ⟨y, rfl, hy⟩, _, ⟨z, rfl, hz⟩, rfl⟩
    exact ⟨y * z, rfl, (hy.and hz).mono fun n hn => ⟨_, hn.1, _, hn.2, rfl⟩⟩

/-- Preimage of (0,t) in the subgroup, viewed as a subset of the ultrapower. -/
def strip (H : Subgroup UltraSO3) (f : H → ℝ) (t : ℝ) : Set UltraSO3 :=
  {g | ∃ h : H, ↑h = g ∧ f h ∈ Set.Ioo 0 t}

theorem strip_mul (H : Subgroup UltraSO3) {f : H → ℝ}
    (hf : ∀ x y, f (x * y) = f x + f y) :
    strip H f 1 * strip H f 1 ⊆ strip H f 2 := by
  rintro _ ⟨_, ⟨x, rfl, hx₀, hx₁⟩, _, ⟨y, rfl, hy₀, hy₁⟩, rfl⟩
  refine ⟨x * y, rfl, ?_⟩
  rw [hf]
  exact ⟨add_pos hx₀ hy₀, by linarith⟩

/-- Interval approximation in a real quotient of a subgroup of the ultrapower.
The normalized mass of the preimage of (0,t) is c t. The inner and outer
approximants are internal sets represented by measurable sets. -/
def IntervalModel (ν : Measure SO3) (A : ℕ → Set SO3) : Prop :=
  ∃ (H : Subgroup UltraSO3) (f : H → ℝ), (∀ x y, f (x * y) = f x + f y) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ t l u : ℝ, 0 < t → l < t * c → t * c < u →
      ∃ D E : ℕ → Set SO3, internal D ⊆ strip H f t ∧ strip H f t ⊆ internal E ∧
        ∀ᶠ n in U, MeasurableSet (D n) ∧ MeasurableSet (E n) ∧
          l * ν.real (A n) < ν.real (D n) ∧ ν.real (E n) < u * ν.real (A n)

/-- Fact 10.1 with an arbitrary strictly positive expansion gap. -/
def CompactGap (ν : Measure SO3) : Prop :=
  ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ ∀ K : Set SO3, IsCompact K → 0 < ν.real K →
    ν.real K < δ → (2 + η) * ν.real K ≤ ν.real (K * K)

/-- The last contradiction in Theorem 10.3. The intervals (0,1) and (0,2)
give an internal product containment. A strict margin absorbs approximation
error. Inner regularity handles the measurable representatives of the model. -/
theorem no_interval_model (hgap : CompactGap μ) {A : ℕ → Set SO3}
    (hpos : ∀ n, 0 < μ.real (A n))
    (hlim : Tendsto (fun n => μ.real (A n)) atTop (𝓝 0)) :
    ¬ IntervalModel μ A := by
  obtain ⟨η, δ, hη, hδ, hK⟩ := hgap
  rintro ⟨H, f, hf, c, hc, h⟩
  have h₂ : 0 < 2 + η := by linarith
  obtain ⟨l, hl₀, hl₁⟩ := exists_between
    (show 2 * c / (2 + η) < c from (div_lt_iff₀' h₂).mpr (by nlinarith))
  obtain ⟨u, hu₀, hu₁⟩ := exists_between ((div_lt_iff₀' h₂).mp hl₀)
  obtain ⟨D, E, hD, hE, hDE⟩ := h 1 l (c + 1) (by norm_num) (by linarith) (by linarith)
  obtain ⟨_, F, _, hF, hF'⟩ := h 2 0 u (by norm_num) (by positivity) hu₀
  have hprod : ∀ᶠ n in U, D n * D n ⊆ F n := by
    apply (internal_mono_iff _ _).mp
    rw [internal_mul]
    exact (Set.mul_subset_mul hD hD).trans ((strip_mul H hf).trans hF)
  have hsub := (internal_mono_iff _ _).mp (hD.trans hE)
  have hsmall : ∀ᶠ n in U, (c + 1) * μ.real (A n) < δ :=
    ((hlim.mono_left Nat.hyperfilter_le_atTop).const_mul _).eventually_lt_const (by simpa)
  obtain ⟨n, hmn, hsubs, hprods, ⟨hDmeas, _, hd, he⟩, _, _, _, hfu⟩ :=
    (hsmall.and (hsub.and (hprod.and (hDE.and hF')))).exists
  have hDsmall := ((measureReal_mono (μ := μ) hsubs).trans_lt he).trans hmn
  have hbound := measurable_of_compact μ h₂ hK hDmeas hDsmall
  have hlt := (hbound.trans (measureReal_mono hprods)).trans_lt hfu
  have hle := mul_lt_mul_of_pos_right hu₁ (hpos n)
  rw [mul_assoc] at hle
  exact hlt.not_ge (hle.trans (mul_lt_mul_of_pos_left hd h₂)).le

/-- Missing input from the ultraproduct and Lie model arguments of Sections 4–10,
including the inverse theorem in Fact 10.2 and the internal approximations of
interval preimages. The input concerns pairs of comparable positive masses. -/
def ModelStep (ν : Measure SO3) : Prop :=
  ∀ θ N : ℝ, 0 < θ → 0 < N → ∀ A B : ℕ → Set SO3,
    Tendsto (fun n => ν.real (A n)) atTop (𝓝 0) →
    Tendsto (fun n => ν.real (B n)) atTop (𝓝 0) →
    (∀ n, MeasurableSet (A n) ∧ MeasurableSet (B n) ∧ MeasurableSet (A n * B n) ∧
      0 < ν.real (A n) ∧ 0 < ν.real (B n) ∧
      ν.real (A n) / N < ν.real (B n) ∧ ν.real (B n) < N * ν.real (A n) ∧
      ν.real (A n * B n) ^ ((1 : ℝ) / 2 + θ) ≤
        ν.real (A n) ^ ((1 : ℝ) / 2 + θ) + ν.real (B n) ^ ((1 : ℝ) / 2 + θ)) →
    IntervalModel ν A

/-- Extract shrinking counterexamples and apply the final contradiction of Theorem 10.3. -/
theorem smallSetBM_of_model_step (hgap : CompactGap μ) (hmodel : ModelStep μ) :
    SmallSetBM μ := by
  intro θ N hθ hN
  by_contra! hbad
  choose A B hAB using fun n : ℕ => hbad (1 / ((n : ℝ) + 1)) (by positivity)
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hA : Tendsto (fun n => μ.real (A n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => measureReal_nonneg) (fun n => (hAB n).2.2.2.2.2.1.le)
  have hB : Tendsto (fun n => μ.real (B n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => measureReal_nonneg) (fun n => (hAB n).2.2.2.2.2.2.1.le)
  apply no_interval_model μ hgap (fun n => (hAB n).2.2.2.1) hA
  apply hmodel θ N hθ hN A B hA hB
  intro n
  obtain ⟨ha, hb, hab, ha₀, hb₀, _, _, hcomp⟩ := hAB n
  exact ⟨ha, hb, hab, ha₀, hb₀, hcomp⟩

/-- Conditional form of the requested statement. Both hypotheses remain open in this file. -/
theorem green_78_of_model_step (μ : Measure SO3)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (hgap : CompactGap μ) (hmodel : ModelStep μ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set SO3, IsOpen A → μ.real A < δ →
      (4 - ε) * μ.real A ≤ μ.real (A * A) :=
  green_78_of_bm μ (smallSetBM_of_model_step μ hgap hmodel)

end Green78Open

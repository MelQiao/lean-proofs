module

public import Solution
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Haar measure in the double-coset coordinate of SO(3)

In the notation of Jing, Tran and Zhang (arXiv:2304.09619), the cap around
the subgroup of rotations fixing the north pole has Haar mass (1 − cos θ)/2.
We recover this from left invariance alone by differentiating polynomial
moments along a rotation, then applying Weierstrass approximation.
-/

@[expose] public section

open MeasureTheory Pointwise Topology Filter Set Real Green78Compact Rotation

namespace Green78Caps

attribute [local instance] soTopologicalGroup soSecondCountable Rotation.soCompact Rotation.soConnected

noncomputable def z (a : SO3) : ℝ := a.val 2 2
noncomputable def x (a : SO3) : ℝ := a.val 0 2
noncomputable def y (a : SO3) : ℝ := a.val 1 2

lemma cont_z : Continuous z :=
  (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
lemma cont_x : Continuous x :=
  (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
lemma cont_y : Continuous y :=
  (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)

lemma norm_xyz (a : SO3) : x a ^ 2 + y a ^ 2 + z a ^ 2 = 1 := by
  simpa [x,y,z,sq] using cols a 2 2

lemma z_mem (a : SO3) : z a ∈ Icc (-1) 1 := by
  constructor <;> nlinarith [norm_xyz a, sq_nonneg (x a), sq_nonneg (y a)]

lemma xy (a : SO3) (t : ℝ) : x (Y t * a) = cos t * x a + sin t * z a := by
  change ((Y t).val * a.val) 0 2 = _
  simp [Matrix.mul_apply, Fin.sum_univ_three,Y,x,z]

lemma zy (a : SO3) (t : ℝ) : z (Y t * a) = -sin t * x a + cos t * z a := by
  change ((Y t).val * a.val) 2 2 = _
  simp [Matrix.mul_apply, Fin.sum_univ_three,Y,x,z]

lemma xz (a : SO3) : x (Z (π/2) * a) = - y a := by
  change ((Z (π/2)).val * a.val) 0 2 = _
  simp [Matrix.mul_apply, Fin.sum_univ_three,Z,y]

lemma zz (a : SO3) (t : ℝ) : z (Z t * a) = z a := by
  change ((Z t).val * a.val) 2 2 = _
  simp [Matrix.mul_apply, Fin.sum_univ_three,Z,z]

variable (μ : Measure SO3) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

omit [μ.IsMulLeftInvariant] in
lemma iSO {f : SO3 → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Differentiate a left translate of a function with continuous infinitesimal derivative. -/
lemma infinitesimal {f g : SO3 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ a t, HasDerivAt (fun u => f (Y u * a)) (g (Y t * a)) t) :
    (∫ a, g a ∂μ) = 0 := by
  let F := fun (t : ℝ) (a : SO3) => f (Y t * a)
  let G := fun (t : ℝ) (a : SO3) => g (Y t * a)
  have hc (t : ℝ) : Continuous (F t) := hf.comp (continuous_const.mul continuous_id)
  have hc' (t : ℝ) : Continuous (G t) := hg.comp (continuous_const.mul continuous_id)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have h' := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (μ := μ) (x₀ := 0) (bound := fun _ => C)
    univ_mem (Eventually.of_forall fun t => (hc t).aestronglyMeasurable)
    (iSO μ (hc 0)) (hc' 0).aestronglyMeasurable
    (Eventually.of_forall fun a t _ => hC _ (mem_univ (Y t * a)))
    (integrable_const _) (Eventually.of_forall fun a t _ => hd a t)).2
  have eq : (fun n => ∫ a, F n a ∂μ) = fun _ : ℝ => ∫ a, f a ∂μ :=
    funext fun n => integral_mul_left_eq_self f (Y n)
  have eq' : (∫ a, G 0 a ∂μ) = ∫ a, g a ∂μ := integral_mul_left_eq_self g (Y 0)
  rw [eq,eq'] at h'
  exact h'.unique (hasDerivAt_const _ _)

lemma dx (a : SO3) (t : ℝ) : HasDerivAt (fun u => x (Y u * a)) (z (Y t * a)) t := by
  simp_rw [xy,zy]
  exact ((hasDerivAt_cos _).mul_const _).add ((hasDerivAt_sin _).mul_const _)

lemma dz (a : SO3) (t : ℝ) : HasDerivAt (fun u => z (Y u * a)) (-x (Y t * a)) t := by
  simp_rw [xy,zy]
  convert ((hasDerivAt_sin t).neg.mul_const (x a)).add ((hasDerivAt_cos t).mul_const (z a))
    using 1
  ring

lemma recurrence (n : ℕ) :
    ((n : ℝ) + 3) * (∫ a, z a ^ (n+2) ∂μ) = ((n : ℝ)+1) * (∫ a, z a ^ n ∂μ) := by
  have deriv (a : SO3) (t : ℝ) : HasDerivAt (fun u => x (Y u * a) * z (Y u * a) ^ (n+1))
      (z (Y t * a) ^ (n+2) - ((n : ℝ)+1) * (x (Y t * a) ^ 2 * z (Y t * a) ^ n)) t := by
    convert (dx a t).mul ((dz a t).pow (n+1)) using 1
    simp only [Nat.succ_sub_one, Nat.cast_add, Pi.pow_apply, Nat.cast_one]
    ring
  have hi := infinitesimal μ (f := fun a => x a * z a ^ (n+1))
    (g := fun a => z a ^ (n+2) - ((n : ℝ)+1) * (x a ^ 2 * z a ^ n))
    (cont_x.mul (cont_z.pow _))
    ((cont_z.pow _).sub (continuous_const.mul ((cont_x.pow _).mul (cont_z.pow _)))) deriv
  have hx : Integrable (fun a => x a ^ 2 * z a ^ n) μ := iSO μ ((cont_x.pow 2).mul (cont_z.pow n))
  have hy : Integrable (fun a => y a ^ 2 * z a ^ n) μ := iSO μ ((cont_y.pow 2).mul (cont_z.pow n))
  have hz : Integrable (fun a => z a ^ (n+2)) μ := iSO μ (cont_z.pow (n+2))
  rw [integral_sub hz (hx.const_mul _), integral_const_mul] at hi
  have he := integral_mul_left_eq_self (μ := μ) (fun a => x a ^ 2 * z a ^ n) (Z (π/2))
  simp only [xz,zz,neg_sq] at he
  have hu : (fun a => x a ^ 2 * z a ^ n + y a ^ 2 * z a ^ n + z a ^ (n+2)) =
      fun a => z a ^ n := by
    ext a
    linear_combination z a ^ n * norm_xyz a
  have hu' := congrArg (fun f : SO3 → ℝ => ∫ a, f a ∂μ) hu
  erw [integral_add (hx.add hy) hz, integral_add hx hy] at hu'
  linear_combination 2 * hi + ((n : ℝ)+1) * hu' - ((n : ℝ)+1) * he

lemma moments (n : ℕ) :
    (∫ a, z a ^ n ∂μ) = (1/2 : ℝ) * (∫ u in (-1:ℝ)..1, u^n) := by
  rw [integral_pow]
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    have h := infinitesimal μ cont_x cont_z dx
    norm_num [h]
  | more n ih _ =>
    have h := recurrence μ n
    rw [ih] at h
    rw [show n+2+1=n+1+2 by omega,pow_add (-1:ℝ)]
    push_cast
    rw [show (-1:ℝ)^2 = 1 by norm_num]
    have h₁ : (n : ℝ)+1 ≠ 0 := by positivity
    have h₂ : (n : ℝ)+3 ≠ 0 := by positivity
    rw [show (n : ℝ)+2+1 = n+3 by ring]
    field_simp at h ⊢
    simp only [one_pow] at h ⊢
    linarith

lemma poly_integral (p : Polynomial ℝ) :
    (∫ a, p.eval (z a) ∂μ) = (1/2 : ℝ) * ∫ u in (-1:ℝ)..1, p.eval u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    erw [integral_add (iSO μ (p.continuous.comp cont_z)) (iSO μ (q.continuous.comp cont_z)),
      intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
      (q.continuous.intervalIntegrable _ _), hp, hq]
    ring
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    rw [integral_const_mul, intervalIntegral.integral_const_mul, moments]
    ring

lemma cont_integral (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ a, f (z a) ∂μ) = (1/2 : ℝ) * ∫ u in (-1:ℝ)..1, f u := by
  by_contra hn
  let ε := |(∫ a, f (z a) ∂μ) - (1/2 : ℝ) * ∫ u in (-1:ℝ)..1, f u|/3
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) (by norm_num)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn ε hε
  have h₁ := norm_integral_le_of_norm_le_const
    (μ := μ) (f := fun a => p.eval (z a) - f (z a)) (C := ε)
    (Eventually.of_forall fun a => (hp _ (z_mem a)).le)
  have h₂ := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (-1:ℝ)) (b := 1) (f := fun u => p.eval u - f u) (C := ε)
    (fun u hu => (hp u (Ioc_subset_Icc_self (by
      rwa [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hu))).le)
  erw [integral_sub (iSO μ (p.continuous.comp cont_z)) (iSO μ (hf.comp cont_z)),
    poly_integral,Real.norm_eq_abs,probReal_univ,mul_one] at h₁
  rw [intervalIntegral.integral_sub (p.continuous.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _), Real.norm_eq_abs] at h₂
  norm_num at h₂
  simp only [Function.comp_apply] at h₁
  have he : |(∫ a, f (z a) ∂μ) - (1/2 : ℝ) * ∫ u in (-1:ℝ)..1, f u| ≤ 2*ε :=
    abs_le.mpr (by constructor <;> linarith [le_abs_self ((∫ u in (-1:ℝ)..1, p.eval u) -
      ∫ u in (-1:ℝ)..1, f u), (abs_le.mp h₁).1, (abs_le.mp h₁).2, (abs_le.mp h₂).1,
      (abs_le.mp h₂).2])
  unfold ε at he hε
  linarith

/-- Haar pushes forward to uniform probability measure on the height interval. -/
theorem height_law :
    μ.map z = (1/2 : ENNReal) • volume.restrict (Icc (-1:ℝ) 1) := by
  have : IsFiniteMeasure (volume.restrict (Icc (-1:ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have : IsFiniteMeasure ((1/2 : ENNReal) • volume.restrict (Icc (-1:ℝ) 1)) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map cont_z.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_smul_measure, cont_integral μ f f.continuous, intervalIntegral.integral_of_le
    (by norm_num : (-1:ℝ) ≤ 1), integral_Icc_eq_integral_Ioc]
  norm_num

lemma slab {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    μ.real (z ⁻¹' Icc a b) = (b-a)/2 := by
  rw [measureReal_def, ← Measure.map_apply cont_z.measurable measurableSet_Icc, height_law,
    smul_apply, Measure.restrict_apply measurableSet_Icc,
    inter_eq_self_of_subset_left (Icc_subset_Icc ha hb), smul_eq_mul, ENNReal.toReal_mul]
  change _ * volume.real (Icc a b) = _
  rw [Real.volume_real_Icc, max_eq_left (by linarith)]
  norm_num
  ring

end Green78Caps

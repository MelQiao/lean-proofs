module

public import Concentration
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Skew coordinates near the identity of SO(3)

The skew part of a rotation gives a chart with a quadratic product error.
The symmetric part is recovered to first order from orthogonality. This
makes the product error Lipschitz with an arbitrarily small constant.
-/

@[expose] public section

open MeasureTheory Pointwise Set Topology Green78Compact Rotation Green78Caps Real
open scoped Matrix.Norms.Frobenius

namespace Green78Cover

attribute [local instance] soTopologicalGroup soSecondCountable Rotation.soCompact

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

noncomputable def skew (A : Mat) : E :=
  WithLp.toLp 2 ![A 2 1 - A 1 2,A 0 2 - A 2 0,A 1 0 - A 0 1]

noncomputable def coord (a : SO3) := skew a.val

lemma coord_cont : Continuous coord := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  have h (i j : Fin 3) : Continuous (fun a : SO3 => a.val i j) :=
    (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
  fin_cases i <;> simp <;> exact (h _ _).sub (h _ _)

lemma skew_sub (A B : Mat) : skew (A-B) = skew A - skew B := by
  ext i; fin_cases i <;> simp [skew] <;> ring

lemma skew_residual (A B : Mat) :
    skew (A*B) - (skew A + skew B) = skew ((A-1)*(B-1)) := by
  rw [sub_mul,mul_sub,one_mul,mul_one,skew_sub,skew_sub,skew_sub]
  have he : skew 1 = 0 := by ext i; fin_cases i <;> simp [skew]
  rw [he]
  abel

lemma skew_norm (A : Mat) : ‖A - A.transpose‖^2 = 2 * ‖skew A‖^2 := by
  rw [Matrix.frobenius_norm_def,← sqrt_eq_rpow,sq_sqrt (by positivity),EuclideanSpace.norm_sq_eq]
  simp [skew,Fin.sum_univ_three]
  ring

lemma skew_bound (A : Mat) : ‖skew A‖ ≤ 2 * ‖A‖ := by
  have hu := norm_sub_le A A.transpose
  rw [Matrix.frobenius_norm_transpose] at hu
  nlinarith [skew_norm A,norm_nonneg (A-A.transpose),norm_nonneg A]

lemma ortho_sum (a : SO3) :
    (a.val - 1)*(a.val - 1).transpose = 1 + 1 - (a.val + a.val.transpose) := by
  have h := (Matrix.mem_orthogonalGroup_iff _ _).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp a.prop).1
  rw [Matrix.transpose_sub,Matrix.transpose_one,sub_mul,mul_sub,h,mul_one,one_mul]
  abel

lemma quad_bound (A B A' B' : Mat) :
    ‖(A-1)*(B-1) - (A'-1)*(B'-1)‖ ≤ ‖A-A'‖*‖B-1‖ + ‖A'-1‖*‖B-B'‖ := by
  have he : (A-1)*(B-1) - (A'-1)*(B'-1) = (A-A')*(B-1) + (A'-1)*(B-B') := by
    simp only [sub_mul,mul_sub,mul_one,one_mul]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

lemma coord_inverse {a b : SO3} (ha : ‖a.val-1‖ ≤ 1/2) (hb : ‖b.val-1‖ ≤ 1/2) :
    ‖a.val-b.val‖ ≤ 2 * ‖coord a - coord b‖ := by
  let D := a.val - b.val
  have hu : ‖D+D.transpose‖ ≤ ‖D‖ := by
    have hh := quad_bound a.val a.val.transpose b.val b.val.transpose
    rw [← Matrix.transpose_sub,← Matrix.transpose_one,← Matrix.transpose_sub,
      ← Matrix.transpose_sub,Matrix.frobenius_norm_transpose,Matrix.frobenius_norm_transpose,
      Matrix.transpose_one,ortho_sum,ortho_sum] at hh
    have he : 1 + 1 - (a.val + a.val.transpose) - (1 + 1 - (b.val + b.val.transpose)) =
        -(D+D.transpose) := by unfold D; rw [Matrix.transpose_sub]; abel
    rw [he,norm_neg] at hh
    unfold D at *
    linarith [mul_le_mul_of_nonneg_left ha (norm_nonneg (a.val-b.val)),
      mul_le_mul_of_nonneg_right hb (norm_nonneg (a.val-b.val))]
  have he : ‖D-D.transpose‖ ≤ 2*‖skew D‖ := by
    nlinarith [skew_norm D,norm_nonneg (skew D)]
  have ht := norm_add_le (D+D.transpose) (D-D.transpose)
  rw [show D+D.transpose+(D-D.transpose) = (2:ℝ) • D by rw [two_smul]; abel,
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at ht
  unfold coord
  rw [← skew_sub]
  change ‖D‖ ≤ 2 * ‖skew D‖
  linarith

lemma product_error {r : ℝ} (hr : r ≤ 1/2) {a b x y : SO3}
    (ha : ‖a.val-1‖ ≤ r) (hb : ‖b.val-1‖ ≤ r)
    (hx : ‖x.val-1‖ ≤ r) (hy : ‖y.val-1‖ ≤ r) :
    ‖(coord (a*b)-coord (x*y))-((coord a+coord b)-(coord x+coord y))‖ ≤
      4*r*(‖coord a-coord x‖+‖coord b-coord y‖) := by
  have h₁ := coord_inverse (ha.trans hr) (hx.trans hr)
  have h₂ := coord_inverse (hb.trans hr) (hy.trans hr)
  have he : (coord (a*b)-coord (x*y))-((coord a+coord b)-(coord x+coord y)) =
      skew ((a.val-1)*(b.val-1) - (x.val-1)*(y.val-1)) := by
    rw [skew_sub,← skew_residual,← skew_residual]
    change (coord (a*b)-coord (x*y))-((coord a+coord b)-(coord x+coord y)) =
      (coord (a*b)-(coord a+coord b))-(coord (x*y)-(coord x+coord y))
    abel
  rw [he]
  refine (skew_bound _).trans ?_
  have hp := (norm_nonneg _).trans ha
  linarith [quad_bound a.val b.val x.val y.val,
    mul_le_mul h₁ hb (norm_nonneg _) (by positivity),
    mul_le_mul hx h₂ (norm_nonneg _) hp]

lemma chart_size (a : SO3) : ‖a.val-1‖^2 = 8*chord a^2 := by
  rw [Matrix.frobenius_norm_def,← sqrt_eq_rpow,sq_sqrt (by positivity),chord_sq]
  simp [Fin.sum_univ_three,Matrix.trace_fin_three]
  have h (i : Fin 3) : a.val 0 i^2+a.val 1 i^2+a.val 2 i^2 = 1 := by
    simpa [sq] using cols a i i
  linarith [h 0,h 1,h 2]

lemma rotated_coord (g : SO3) (t : ℝ) (n : Fin 3) :
    coord (g*Z t*g⁻¹) n = 2*sin t * g.val n 2 := by
  obtain ⟨i,j,k,rfl⟩ := euler g
  have he : Z i*Y j*Z k*Z t*(Z i*Y j*Z k)⁻¹ = Z i*Y j*Z t*(Z i*Y j)⁻¹ := by
    rw [mul_inv_rev,mul_assoc (Z i * Y j) (Z k),← Z_add,add_comm k,Z_add]
    simp only [mul_assoc,mul_inv_cancel_left]
  rw [he]
  let M := (Z i).val * (Y j).val
  change skew (M*(Z t).val*M.transpose) n = 2*sin t * (M*(Z k).val) n 2
  fin_cases n <;>
    simp only [skew,WithLp.ofLp_toLp,
      Matrix.mul_apply,Fin.sum_univ_three,Matrix.transpose_apply,M] <;>
    simp [Z,Y] <;> ring_nf
  linear_combination 2 * cos j * sin t * sin_sq_add_cos_sq i

lemma coord_open_ball {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) :
    Metric.ball (0:E) (r/4) ⊆ coord '' {a : SO3 | ‖a.val-1‖ ≤ r} := by
  intro w hw
  rw [mem_ball_zero_iff] at hw
  by_cases hz : w = 0
  · refine ⟨1,by change ‖(1:Mat)-1‖ ≤ r; simpa using hr.le,?_⟩
    rw [hz]
    change skew 1 = 0
    ext i; fin_cases i <;> simp [skew]
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr hz
  have he : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = ‖w‖^2 := by
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  obtain ⟨g,hg⟩ := unit_column (v := fun i => w i / ‖w‖) (by
    simp only [div_pow,← add_div,he,div_self (pow_ne_zero 2 hp.ne')])
  let t := arcsin (‖w‖/2)
  have ht : sin t = ‖w‖/2 := sin_arcsin (by linarith) (by linarith)
  refine ⟨g*Z t*g⁻¹,?_,?_⟩
  · have hu := arcsin_le_pi_div_two (‖w‖/2)
    have hl := arcsin_nonneg.mpr (show 0 ≤ ‖w‖/2 by positivity)
    have hcos : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by unfold t; linarith [pi_pos],hu⟩
    change ‖(g*Z t*g⁻¹).val-1‖ ≤ _
    apply le_of_sq_le_sq _ hr.le
    rw [chart_size,chord_sq,trace_conj]
    simp [Z,Matrix.trace_fin_three]
    have hsq := sin_sq_add_cos_sq t
    rw [ht] at hsq
    nlinarith [cos_le_one t]
  · ext i
    rw [rotated_coord,ht,hg]
    field_simp

end Green78Cover

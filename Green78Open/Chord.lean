module

public import Geometric

/-!
# Chord length on SO(3)

The length is the sine of half the principal angle. Its product identity
gives a bi-invariant distance and a quantitative step towards a target
rotation by composing with a suitably aligned shorter rotation.
-/

@[expose] public section

open MeasureTheory Pointwise Set Topology Green78Compact Rotation Green78Caps Real

namespace Green78Cover

attribute [local instance] soTopologicalGroup soSecondCountable Rotation.soCompact

noncomputable def rot (g : SO3) (t : ℝ) := g * Z (2*t) * g⁻¹

noncomputable def chord (a : SO3) := √((3 - a.val.trace)/4)

lemma chord_cont : Continuous chord :=
  ((continuous_const.sub continuous_subtype_val.matrix_trace).div_const _).sqrt

lemma chord_nonneg (a : SO3) : 0 ≤ chord a := Real.sqrt_nonneg _

lemma trace_comm (a b : SO3) : (a*b).val.trace = (b*a).val.trace :=
  Matrix.trace_mul_comm a.val b.val

lemma trace_conj (g a : SO3) : (g*a*g⁻¹).val.trace = a.val.trace := by
  rw [trace_comm,inv_mul_cancel_left]

lemma chord_comm (a b : SO3) : chord (a*b) = chord (b*a) := by
  unfold chord; rw [trace_comm]

lemma chord_conj (g a : SO3) : chord (g*a*g⁻¹) = chord a := by
  unfold chord; rw [trace_conj]

lemma Z_inv (t : ℝ) : (Z t)⁻¹ = Z (-t) := by
  rw [inv_eq_iff_mul_eq_one,← Z_add,add_neg_cancel,Z_zero]

lemma rot_inv (g : SO3) (t : ℝ) : (rot g t)⁻¹ = rot g (-t) := by
  simp only [rot,mul_inv_rev,inv_inv,Z_inv,mul_neg,mul_assoc]

lemma rot_conj (x g : SO3) (t : ℝ) : x * rot g t * x⁻¹ = rot (x*g) t := by
  simp only [rot,mul_inv_rev,mul_assoc]

lemma rot_zero (g : SO3) : rot g 0 = 1 := by simp [rot,Z_zero]

lemma trace_rot (g : SO3) (t : ℝ) : (rot g t).val.trace = 3 - 4*sin t^2 := by
  unfold rot
  rw [trace_conj]
  simp [Z,Matrix.trace_fin_three,cos_two_mul]
  linarith [sin_sq_add_cos_sq t]

lemma chord_rot (g : SO3) (t : ℝ) : chord (rot g t) = |sin t| := by
  unfold chord
  rw [trace_rot,show (3-(3-4*sin t^2))/4 = sin t^2 by ring,sqrt_sq_eq_abs]

lemma walk (a : SO3) : ∃ g t, t ∈ Icc 0 (π/2) ∧ a = rot g t := by
  by_cases h : a = 1
  · exact ⟨1,0,⟨le_rfl,by positivity⟩,h.trans (rot_zero _).symm⟩
  obtain ⟨g,t,ht,he⟩ := principal_angle h
  refine ⟨g,t/2,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
  rw [he,rot,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma chord_principal (g : SO3) {t : ℝ} (ht : t ∈ Icc 0 (π/2)) :
    chord (rot g t) = sin t := by
  rw [chord_rot,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos]))]

lemma chord_inv (a : SO3) : chord a⁻¹ = chord a := by
  obtain ⟨g,t,_,rfl⟩ := walk a
  rw [rot_inv,chord_rot,chord_rot,sin_neg,abs_neg]

lemma chord_zero (a : SO3) : chord a = 0 ↔ a = 1 := by
  obtain ⟨g,t,ht,rfl⟩ := walk a
  constructor
  · rw [chord_principal g ht]
    intro h
    have he : t = 0 := le_antisymm (le_of_not_gt fun h' =>
      (sin_pos_of_pos_of_lt_pi h' (by linarith [ht.2,pi_pos])).ne' h) ht.1
    rw [he,rot_zero]
  · intro h
    rw [h,← rot_zero 1,chord_rot,sin_zero,abs_zero]

lemma chord_sq (a : SO3) : chord a ^ 2 = (3-a.val.trace)/4 := by
  obtain ⟨g,t,ht,rfl⟩ := walk a
  rw [chord_principal _ ht,trace_rot]
  ring

lemma trace_axes (g h : SO3) (s t : ℝ) :
    (rot g s * rot h t).val.trace = (Z (2*s) * rot (g⁻¹*h) t).val.trace := by
  rw [← trace_conj g⁻¹ (rot g s * rot h t)]
  simp only [rot,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]

lemma chord_axes (g h : SO3) (s t : ℝ) :
    chord (rot g s * rot h t)^2 = 1 - (cos s*cos t - z (g⁻¹*h)*sin s*sin t)^2 := by
  rw [chord_sq,trace_axes]
  obtain ⟨i,j,k,he⟩ := euler (g⁻¹*h)
  rw [he,zz_right,zz,height_Y]
  have hc (x y : ℝ) : Z x * Z y = Z y * Z x := by rw [← Z_add,← Z_add,add_comm]
  have he' : Z (2*s) * rot (Z i * Y j * Z k) t =
      Z i * (Z (2*s) * (Y j * Z (2*t) * (Y j)⁻¹)) * (Z i)⁻¹ := by
    unfold rot
    rw [mul_inv_rev,mul_inv_rev,mul_assoc (Z i * Y j) (Z k),hc k]
    simp only [mul_assoc,mul_inv_cancel_left]
    rw [← mul_assoc,hc (2*s)]
    simp only [mul_assoc]
  rw [he',trace_conj]
  change (3 - ((Z (2*s)).val * ((Y j).val * (Z (2*t)).val * ((Y j)⁻¹).val)).trace) / 4 = _
  have hy : ((Y j)⁻¹).val = (Y j).val.transpose := rfl
  rw [hy]
  simp only [Matrix.trace_fin_three,Matrix.mul_apply,Fin.sum_univ_three,Matrix.transpose_apply]
  simp [Z,Y,cos_two_mul,sin_two_mul]
  have he₁ : sin j ^ 2 = 1 - cos j ^ 2 := by linarith [sin_sq_add_cos_sq j]
  have he₂ : sin t ^ 2 = 1 - cos t ^ 2 := by linarith [sin_sq_add_cos_sq t]
  have he₃ : sin s ^ 2 = 1 - cos s ^ 2 := by linarith [sin_sq_add_cos_sq s]
  ring_nf
  simp only [he₁,he₂,he₃]
  ring

lemma chord_le_one (a : SO3) : chord a ≤ 1 := by
  obtain ⟨g,t,ht,rfl⟩ := walk a
  rw [chord_principal _ ht]
  exact sin_le_one _

lemma chord_mul (a b : SO3) : chord (a*b) ≤ chord a + chord b := by
  by_cases hp : 1 ≤ chord a + chord b
  · exact (chord_le_one _).trans hp
  obtain ⟨g,s,hs,rfl⟩ := walk a
  obtain ⟨h,t,ht,rfl⟩ := walk b
  rw [chord_principal _ hs,chord_principal _ ht] at hp ⊢
  have ha := sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2,pi_pos])
  have hb := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos])
  have hua := cos_nonneg_of_mem_Icc (x := s) ⟨by linarith [hs.1,pi_pos],hs.2⟩
  have hub := cos_nonneg_of_mem_Icc (x := t) ⟨by linarith [ht.1,pi_pos],ht.2⟩
  have h₁ : 0 ≤ cos s*cos t - sin s*sin t := by
    have h₀ : 0 ≤ 1 - sin s^2 - sin t^2 := by nlinarith
    have hu : (cos s*cos t)^2 - (sin s*sin t)^2 = 1 - sin s^2 - sin t^2 := by
      rw [mul_pow,mul_pow,show cos s^2 = 1 - sin s^2 by linarith [sin_sq_add_cos_sq s],
        show cos t^2 = 1 - sin t^2 by linarith [sin_sq_add_cos_sq t]]
      ring
    nlinarith [mul_nonneg hua hub,mul_nonneg ha hb]
  have h₂ : cos s*cos t - sin s*sin t ≤ cos s*cos t - z (g⁻¹*h)*sin s*sin t := by
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (z_mem (g⁻¹*h)).2 ha) hb]
  have h₃ : sin (s+t) ≤ sin s + sin t := by
    rw [sin_add]
    exact add_le_add (mul_le_of_le_one_right ha (cos_le_one _))
      (mul_le_of_le_one_left hb (cos_le_one _))
  have h₄ := sin_sq_add_cos_sq (s+t)
  rw [cos_add] at h₄
  apply le_trans _ h₃
  have h₅ : 0 ≤ sin (s+t) := sin_nonneg_of_nonneg_of_le_pi (add_nonneg hs.1 ht.1)
    (by linarith [hs.2,ht.2])
  nlinarith only [h₄,h₅,chord_axes g h s t,mul_self_le_mul_self h₁ h₂,
    chord_nonneg (rot g s*rot h t)]

lemma chord_parallel (g h : SO3) (t : ℝ) :
    chord ((rot g t)⁻¹ * rot h t)^2 =
      (1-z (g⁻¹*h))*sin t^2 * (2 - (1-z (g⁻¹*h))*sin t^2) := by
  rw [rot_inv,chord_axes,sin_neg,cos_neg,← sq,show cos t^2 = 1 - sin t^2 by
    linarith [sin_sq_add_cos_sq t]]
  ring

lemma chord_shift (g h : SO3) (t : ℝ) :
    chord ((rot g t)⁻¹ * rot h t)^2 ≤ 2*(1-z (g⁻¹*h))*sin t^2 := by
  rw [chord_parallel]
  nlinarith [sq_nonneg ((1-z (g⁻¹*h))*sin t^2)]

lemma chord_separate (g h : SO3) {t : ℝ} (ht : sin t^2 ≤ 1/2) :
    (1-z (g⁻¹*h))*sin t^2 ≤ chord ((rot g t)⁻¹ * rot h t)^2 := by
  rw [chord_parallel]
  apply le_mul_of_one_le_right (mul_nonneg (sub_nonneg.mpr (z_mem _).2) (sq_nonneg _))
  linarith [mul_le_mul (show 1-z (g⁻¹*h) ≤ 2 by linarith [(z_mem (g⁻¹*h)).1])
    ht (sq_nonneg _) (by norm_num)]

lemma cos_half {t : ℝ} (ht : t ∈ Icc 0 (π/2)) (h : sin t ≤ 1/2) : 1/2 ≤ cos t := by
  have hx := cos_nonneg_of_mem_Icc (x := t) ⟨by linarith [ht.1,pi_pos],ht.2⟩
  have hy := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos])
  nlinarith [sin_sq_add_cos_sq t]

lemma chord_descent {g h : SO3} {s t d : ℝ} (hs : s ∈ Icc 0 (π/2))
    (ht : t ∈ Icc 0 (π/2)) (hsmall : sin t ≤ 1/2) (hd' : d ≤ 1)
    (hshort : 4*sin s ≤ d*sin t) (hz : d ≤ |z (g⁻¹*h)|) :
    ∃ a ∈ ({rot g s,(rot g s)⁻¹} : Set SO3),
      chord (a⁻¹ * rot h t) ≤ sin t - d*sin s/8 := by
  have ha := sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2,pi_pos])
  have hb := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos])
  have hle := mul_le_of_le_one_left hb hd'
  have hcos := mul_le_mul (cos_half hs (by linarith)) (cos_half ht hsmall)
    (by norm_num) (by linarith [cos_half hs (by linarith)])
  let u := cos s*cos t
  let v := z (g⁻¹*h)*sin s*sin t
  have hbound : 1 - (u + |v|)^2 ≤ (sin t - d*sin s/8)^2 := by
    have he : |v| = |z (g⁻¹*h)| * sin s * sin t := by
      simp only [v,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    have hv : d*sin s*sin t ≤ |v| := by
      rw [he]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz ha) hb
    have hu : 1 - u^2 ≤ sin s^2 + sin t^2 := by
      unfold u
      rw [mul_pow,show cos s^2 = 1 - sin s^2 by linarith [sin_sq_add_cos_sq s],
        show cos t^2 = 1 - sin t^2 by linarith [sin_sq_add_cos_sq t]]
      nlinarith [sq_nonneg (sin s*sin t)]
    have hu' : 1/4 ≤ u := by unfold u; linarith
    nlinarith only [hu,mul_le_mul_of_nonneg_right hu' (abs_nonneg v),hv,
      mul_le_mul_of_nonneg_right hshort ha,sq_nonneg |v|,sq_nonneg (d*sin s)]
  have hpos : 0 ≤ sin t - d*sin s/8 := by linarith [mul_le_of_le_one_left ha hd']
  rcases le_total 0 v with hp|hp
  · refine ⟨rot g s,by simp,?_⟩
    rw [abs_of_nonneg hp] at hbound
    have he : chord ((rot g s)⁻¹ * rot h t)^2 = 1 - (u+v)^2 := by
      rw [rot_inv,chord_axes,sin_neg,cos_neg]
      unfold u v
      ring
    exact le_of_sq_le_sq (he.le.trans hbound) hpos
  · refine ⟨(rot g s)⁻¹,by simp,?_⟩
    rw [abs_of_nonpos hp,← sub_eq_add_neg] at hbound
    rw [inv_inv]
    exact le_of_sq_le_sq ((chord_axes g h s t).le.trans hbound) hpos

end Green78Cover

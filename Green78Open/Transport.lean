module

public import VolumeComparison
public import TauCeti.MeasureTheory.OptimalTransport.Brenier
public import TauCeti.Analysis.Convex.MongeAmpere.Interpolation
public import TauCeti.Analysis.Matrix.MinkowskiDeterminant

/-!
# A monotone pairing with large midpoint image

Apply TauCeti's Brenier theorem and the Jacobian equation to the uniform
laws of two compact sets. Starting from the smaller set, the Alexandrov
Hessian has determinant at least one almost everywhere. Concavity of the
determinant root transfers this to the midpoint map.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set TauCeti Topology Filter
open scoped NNReal ENNReal Gradient InnerProductSpace

namespace Green78Cover

lemma midpoint_det {A : E →L[ℝ] E} (hp : A.IsPositive) (hd : 1 ≤ A.det) :
    1 ≤ ((1 - (1/2:ℝ)) • ContinuousLinearMap.id ℝ E + (1/2:ℝ) • A).det := by
  let d := (Module.finrank ℝ E : ℝ)⁻¹
  have hd' : 0 < d := by unfold d; simp [E]
  have hp' : LinearMap.IsPositive A.toLinearMap := hp
  have h := (LinearMap.concaveOn_det_rpow (E := E)).2
    (show (LinearMap.id : E →ₗ[ℝ] E).IsPositive from LinearMap.isPositive_id)
    hp' (show 0 ≤ 1-(1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  let B := (1-(1/2:ℝ)) • ContinuousLinearMap.id ℝ E + (1/2:ℝ) • A
  have hb : 0 < B.det := hp.det_one_sub_smul_id_add_smul_pos (by norm_num) (by norm_num)
  change (1-(1/2:ℝ)) • (LinearMap.det (LinearMap.id : E →ₗ[ℝ] E))^d +
    (1/2:ℝ) • A.det^d ≤ B.det^d at h
  rw [LinearMap.det_id,Real.one_rpow,smul_eq_mul,smul_eq_mul] at h
  apply (Real.rpow_le_rpow_iff zero_le_one hb.le hd').mp
  rw [Real.one_rpow]
  linarith [Real.one_le_rpow hd hd'.le]

variable {X Y : Set E}

lemma cond_density (hx : MeasurableSet X) :
    (ProbabilityTheory.cond vol X).rnDeriv vol =ᵐ[vol]
      X.indicator (fun _ => (vol X)⁻¹) := by
  rw [ProbabilityTheory.cond,← withDensity_const,← withDensity_indicator hx]
  exact rnDeriv_withDensity _ (measurable_const.indicator hx)

lemma cond_supported (hx : MeasurableSet X) :
    ∀ᵐ x ∂ProbabilityTheory.cond vol X, x ∈ X := by
  rw [ae_iff,cond_apply hx]
  change (vol X)⁻¹ * vol (X ∩ Xᶜ) = 0
  simp

lemma cond_good (hx : IsCompact X) {P : E → Prop} (h : ∀ᵐ x ∂ProbabilityTheory.cond vol X, P x) :
    ∃ S : Set E, S ⊆ X ∧ MeasurableSet S ∧ vol S = vol X ∧ ∀ x ∈ S, P x := by
  obtain ⟨N,hN,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  rw [cond_apply hx.measurableSet,mul_eq_zero] at hn
  have he := hn.resolve_left (ENNReal.inv_ne_zero.mpr hx.measure_ne_top)
  exact ⟨X \ N,sdiff_subset,hx.measurableSet.diff hm,measure_sdiff_null' he,
    fun x hx => by_contra fun h => hx.2 (hN h)⟩

lemma midpoint_image {u : E → EReal} {H : E → E →L[ℝ] E} {S : Set E}
    (hs : MeasurableSet S)
    (hP : ∀ x ∈ S, subdifferential (innerₗ E) u x = {(∇ fun x' => (u x').toReal) x} ∧
      (H x).IsPositive ∧ ∀ ε > 0, ∀ᶠ x' in 𝓝 x, ∀ y' ∈ subdifferential (innerₗ E) u x',
        ‖y' - (∇ fun x' => (u x').toReal) x - H x (x' - x)‖ ≤ ε * ‖x' - x‖)
    (hd : ∀ x ∈ S, 1 ≤ (H x).det) :
    vol S ≤ vol ((fun x => (1/2:ℝ) • (x+(∇ fun x' => (u x').toReal) x)) '' S) := by
  have he := withDensity_image_smul_add_smul_gradient_eq_setLIntegral vol hs hP
    (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num) 1
  rw [withDensity_one] at he
  rw [show (fun x => (1/2:ℝ) • (x+(∇ fun x' => (u x').toReal) x)) =
      (fun x => (1-(1/2:ℝ)) • x + (1/2:ℝ) • (∇ fun x' => (u x').toReal) x)
        by simp only [smul_add,show 1-(1/2:ℝ) = 1/2 by norm_num],he]
  have h₁ : vol S = ∫⁻ _ in S, (1:ℝ≥0∞) ∂vol := by simp
  rw [h₁]
  refine setLIntegral_mono' hs (fun x hx => ?_)
  simp only [Pi.one_apply,mul_one]
  exact ENNReal.one_le_ofReal.mpr (midpoint_det (hP x hx).2.1 (hd x hx))


/-- A monotone Euclidean transport pairing with a large midpoint image. -/
theorem midpoint_pairing (hx : IsCompact X) (hy : IsCompact Y)
    (hp : 0 < vol X) (hle : vol X ≤ vol Y) :
    ∃ (S : Set E) (T : E → E), S ⊆ X ∧ MapsTo T S Y ∧
      (∀ x ∈ S, ∀ y ∈ S, 0 ≤ ⟪x-y,T x-T y⟫_ℝ) ∧
      vol X ≤ vol ((fun x => (1/2:ℝ) • (x+T x)) '' S) := by
  let μ := ProbabilityTheory.cond vol X
  let ν := ProbabilityTheory.cond vol Y
  have hp' := hp.trans_le hle
  let : IsProbabilityMeasure μ := cond_isProbabilityMeasure_of_finite hp.ne' hx.measure_ne_top
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_finite hp'.ne' hy.measure_ne_top
  have hμ : μ ≪ vol := cond_absolutelyContinuous
  have hν : ν ≪ vol := cond_absolutelyContinuous
  have hfin := transportCost_norm_sub_sq_div_two_ne_top_of_ae_mem_of_isBounded
    hx.isBounded hy.isBounded (cond_supported hx.measurableSet) (cond_supported hy.measurableSet)
  obtain ⟨u,hconv,_,hbot,hT,H,hH,hjac⟩ :=
    exists_isKantorovichOptimalTransportMap_gradient_and_rnDeriv_ae_eq hμ hν hfin
  let T := ∇ fun x => (u x).toReal
  have hy' : ∀ᵐ y ∂ν, y ∈ Y ∧ ν.rnDeriv vol y = (vol Y)⁻¹ := by
    filter_upwards [cond_supported hy.measurableSet, hν.ae_le (cond_density hy.measurableSet)]
      with y h₁ h₂
    exact ⟨h₁,h₂.trans (indicator_of_mem h₁ _)⟩
  have hgood : ∀ᵐ x ∂μ, T x ∈ Y ∧ 1 ≤ (H x).det ∧ subdifferential (innerₗ E) u x = {T x} ∧
      (H x).IsPositive ∧ ∀ ε > 0, ∀ᶠ x' in 𝓝 x, ∀ y' ∈ subdifferential (innerₗ E) u x',
        ‖y' - T x - H x (x' - x)‖ ≤ ε * ‖x' - x‖ := by
    filter_upwards [cond_supported hx.measurableSet, hμ.ae_le (cond_density hx.measurableSet),
      hT.toHasLaw.ae hy', hμ.ae_le hjac,hμ.ae_le hH,
      hμ.ae_le (ae_eventually_ne_top_and_differentiableAt_toReal hconv hbot)]
      with x hx' hdx hdy hj hh hdiff
    have he := ((hdx.trans (indicator_of_mem hx' _)).symm.trans hj)
    have hdom : x ∈ interior {x | u x ≠ ⊤} := by
      by_contra hn
      rw [indicator_of_notMem hn] at he
      exact ENNReal.inv_ne_zero.mpr hx.measure_ne_top he
    rw [indicator_of_mem hdom,hdy.2] at he
    have hdet : 1 ≤ (H x).det := by
      apply ENNReal.one_le_ofReal.mp
      apply (ENNReal.mul_le_mul_iff_left (ENNReal.inv_ne_zero.mpr hy.measure_ne_top)
        (ENNReal.inv_ne_top.mpr hp'.ne')).mp
      rw [one_mul,← he]
      exact ENNReal.inv_le_inv.mpr hle
    have hne : u x ≠ ⊤ := interior_subset hdom
    obtain ⟨hd,hd'⟩ := hdiff hne
    refine ⟨hdy.1,hdet,?_,hh hne⟩
    exact Subset.antisymm (fun y hy => mem_singleton_iff.mpr
      (gradient_toReal_eq_of_mem_subdifferential hy hd hd').symm)
      (singleton_subset_iff.mpr (gradient_toReal_mem_subdifferential hconv hbot hne hd'))
  obtain ⟨S,hs,hS,hm,hP⟩ := cond_good hx hgood
  refine ⟨S,T,hs,fun x h => (hP x h).1,?_,?_⟩
  · intro x hx y hy
    have hg (a : E) (ha : a ∈ S) : T a ∈ subdifferential (innerₗ E) u a := by
      rw [(hP a ha).2.2.1]; exact mem_singleton _
    rw [inner_sub_right]
    exact sub_nonneg.mpr (apply_le_apply_of_mem_subdifferential (innerₗ E) (hg y hy) (hg x hx))
  · rw [← hm]
    exact midpoint_image (u := u) (H := H) hS (fun x hx => (hP x hx).2.2)
      (fun x hx => (hP x hx).2.1)

end Green78Cover

module

public import Chart
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Haar measure and volume in skew coordinates

On a shrinking neighbourhood, translations in coordinates have Lipschitz
constant tending to one. A double count of a compact subset of SO(3) × ℝ³
then compares Haar measure and coordinate volume up to a common factor.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Pointwise Set Topology Green78Compact Rotation
open scoped Matrix.Norms.Frobenius NNReal ENNReal

namespace Green78Cover

attribute [local instance] soTopologicalGroup soSecondCountable Rotation.soCompact

noncomputable abbrev vol : Measure E := μH[Module.finrank ℝ E]

lemma image_volume {ι : Type*} [Nonempty ι] {S : Set ι} {f g : ι → E} {k : ℝ}
    (hk : 0 ≤ k) (h : ∀ x ∈ S, ∀ y ∈ S, ‖g x - g y‖ ≤ k * ‖f x - f y‖)
    {U : Set E} (hu : f '' S ⊆ U) (hc : IsCompact U) :
    vol.real (g '' S) ≤ k^3 * vol.real U := by
  let t := Function.invFunOn f S
  let K : ℝ≥0 := ⟨k,hk⟩
  have hlip : LipschitzOnWith K (g ∘ t) (f '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h₁ := Function.invFunOn_pos hx
    have h₂ := Function.invFunOn_pos hy
    have he := h _ h₁.1 _ h₂.1
    rw [h₁.2,h₂.2] at he
    rw [dist_eq_norm,dist_eq_norm]
    exact he
  have he : g '' S ⊆ (g ∘ t) '' (f '' S) := by
    rintro _ ⟨x,hx,rfl⟩
    have hf := mem_image_of_mem f hx
    have hh := Function.invFunOn_pos hf
    have hm := h _ hh.1 x hx
    rw [hh.2,sub_self,norm_zero,mul_zero] at hm
    exact ⟨_,hf,sub_eq_zero.mp (norm_le_zero_iff.mp hm)⟩
  have hv : vol (g '' S) ≤ (K:ℝ≥0∞)^3 * vol U := by
    have hw := hlip.hausdorffMeasure_image_le (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
    rw [ENNReal.rpow_natCast] at hw
    have heq : (K:ℝ≥0∞) ^ Module.finrank ℝ E = (K:ℝ≥0∞)^3 := by simp [E]
    rw [heq] at hw
    refine (measure_mono he).trans (hw.trans (mul_le_mul_of_nonneg_left (measure_mono hu) zero_le))
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    hc.measure_ne_top) hv
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal] at hm
  exact hm

def patch (r : ℝ) : Set SO3 := {a | ‖a.val-1‖ ≤ r}

lemma patch_inv {r : ℝ} {g : SO3} (hg : g ∈ patch r) : g⁻¹ ∈ patch r := by
  change ‖g.val.transpose-1‖ ≤ r
  rw [← Matrix.transpose_one,← Matrix.transpose_sub,Matrix.frobenius_norm_transpose]
  exact hg

lemma patch_mono {r s : ℝ} (h : r ≤ s) : patch r ⊆ patch s := fun _ hx => le_trans hx h

lemma patch_closed (r : ℝ) : IsClosed (patch r) :=
  isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const

lemma patch_nhds {r : ℝ} (hr : 0 < r) : patch r ∈ 𝓝 1 := by
  have hc : Continuous (fun a : SO3 => ‖a.val-1‖) :=
    (continuous_subtype_val.sub continuous_const).norm
  have hh := (isOpen_lt hc (continuous_const (y := r))).mem_nhds
    (x := (1:SO3)) (by change ‖(1:Mat)-1‖ < r; simpa using hr)
  exact Filter.mem_of_superset hh (fun _ h => le_of_lt h)

lemma patch_inj {r : ℝ} (hr : r ≤ 1/2) : InjOn coord (patch r) := by
  intro a ha b hb h
  have he := coord_inverse (le_trans ha hr) (le_trans hb hr)
  rw [h,sub_self,norm_zero,mul_zero] at he
  exact Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp he))

variable {A C K : Set SO3} {r k : ℝ}

lemma translate_bound (hA : IsCompact A) (ha : A ⊆ patch r)
    (hr : r ≤ 1/2) {g : SO3} (hg : g ∈ patch r) (hk : 1+4*r ≤ k) :
    vol.real (coord '' (g • A)) ≤ k^3 * vol.real (coord '' A) := by
  have hp : 0 ≤ r := (norm_nonneg _).trans hg
  have he : coord '' (g • A) = (fun x : SO3 => coord (g*x)) '' A := image_image _ _ _
  rw [he]
  refine image_volume (by linarith) ?_ (Subset.refl _) (hA.image coord_cont)
  intro x hx y hy
  have hu := product_error hr hg (ha hx) hg (ha hy)
  rw [add_sub_add_left_eq_sub,sub_self,norm_zero,zero_add] at hu
  linarith [norm_sub_norm_le (coord (g*x)-coord (g*y)) (coord x - coord y),
    mul_le_mul_of_nonneg_right hk (norm_nonneg (coord x - coord y))]

variable (μ : Measure SO3) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

lemma chart_fubini (hK : IsCompact K) (hin : InjOn coord K) (hA : IsCompact A) :
    ∫⁻ g, vol (coord '' (K ∩ g • A)) ∂μ = μ A⁻¹ * vol (coord '' K) := by
  let S := (fun p : SO3 × SO3 => (p.1*p.2⁻¹,coord p.1)) '' (K ×ˢ A)
  have hs : MeasurableSet S := ((hK.prod hA).image
    ((continuous_fst.mul continuous_snd.inv).prodMk (coord_cont.comp continuous_fst))).measurableSet
  have hx (g : SO3) : Prod.mk g ⁻¹' S = coord '' (K ∩ g • A) := by
    ext z
    constructor
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,he⟩
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      exact ⟨u,⟨hu,mem_smul_set.mpr ⟨v,hv,(eq_mul_inv_iff_mul_eq.mp h₁.symm)⟩⟩,h₂⟩
    · rintro ⟨u,⟨hu,hu'⟩,rfl⟩
      obtain ⟨v,hv,rfl⟩ := mem_smul_set.mp hu'
      exact ⟨(g*v,v),⟨hu,hv⟩,by simp⟩
  have hy (z : E) : μ ((fun g => (g,z)) ⁻¹' S) =
      (coord '' K).indicator (fun _ => μ A⁻¹) z := by
    by_cases hz : z ∈ coord '' K
    · rw [indicator_of_mem hz]
      obtain ⟨a,ha,rfl⟩ := hz
      have he : (fun g => (g,coord a)) ⁻¹' S = a • A⁻¹ := by
        ext g
        constructor
        · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,he⟩
          obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
          exact mem_smul_set.mpr ⟨_,inv_mem_inv.mpr hv,by rw [← hin hu ha h₂]; exact h₁⟩
        · intro hg
          obtain ⟨v,hv,rfl⟩ := mem_smul_set.mp hg
          exact ⟨(a,v⁻¹),⟨ha,mem_inv.mp hv⟩,by simp⟩
      rw [he,measure_smul]
    · rw [indicator_of_notMem hz]
      have he : (fun g => (g,z)) ⁻¹' S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro g ⟨⟨u,v⟩,⟨hu,_⟩,he⟩
        exact hz ⟨u,hu,(Prod.mk.inj he).2⟩
      rw [he,measure_empty]
  have h := (Measure.prod_apply (μ := μ) (ν := vol) hs).symm.trans (Measure.prod_apply_symm hs)
  simp_rw [hx,hy] at h
  rw [h,lintegral_indicator (hK.image coord_cont).measurableSet,setLIntegral_const]

lemma coord_upper (hK : IsCompact K) (hki : K ⊆ patch r)
    (hC : IsCompact C) (hc : C ⊆ patch r)
    (hp : 0 < r) (hr : r ≤ 1/2) (hk : 1+4*r ≤ k)
    (hA : IsCompact A) (ha : C*A ⊆ K) :
    μ.real C * vol.real (coord '' A) ≤ k^3 * (μ.real A * vol.real (coord '' K)) := by
  have hpk : 0 ≤ k := by linarith
  have he : ∫⁻ g, C.indicator (fun _ => vol (coord '' A)) g ∂μ ≤
      ∫⁻ g, ENNReal.ofReal (k^3) * vol (coord '' (K ∩ g • A)) ∂μ := by
    apply lintegral_mono
    intro g
    dsimp only
    by_cases hg : g ∈ C
    · rw [indicator_of_mem hg]
      have hs := (smul_set_subset_mul hg).trans ha
      rw [inter_eq_self_of_subset_right hs]
      have hh := translate_bound (hA.smul g) (hs.trans hki) hr (patch_inv (hc hg)) hk
      rw [smul_smul,inv_mul_cancel,one_smul] at hh
      have hu := ENNReal.ofReal_le_ofReal hh
      rwa [ENNReal.ofReal_mul (by positivity : 0 ≤ k^3),measureReal_def,measureReal_def,
        ENNReal.ofReal_toReal (hA.image coord_cont).measure_ne_top,
        ENNReal.ofReal_toReal ((hA.smul g).image coord_cont).measure_ne_top] at hu
    · rw [indicator_of_notMem hg]
      exact zero_le
  rw [lintegral_indicator hC.measurableSet,setLIntegral_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,chart_fubini μ hK ((patch_inj hr).mono hki) hA] at he
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (measure_ne_top μ A⁻¹) (hK.image coord_cont).measure_ne_top)) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ k^3)] at hu
  rw [mul_comm (μ.real C),← real_inv μ hA]
  exact hu

lemma coord_lower (hK : IsCompact K) (hki : K ⊆ patch r)
    (hp : 0 < r) (hr : r ≤ 1/2) (hk : 1+4*r ≤ k) (hA : IsCompact A)
    (ha : A ⊆ patch r) (hs : K*A⁻¹ ⊆ patch r) :
    μ.real A * vol.real (coord '' K) ≤ k^3 * vol.real (coord '' A) * μ.real (K*A⁻¹) := by
  have hpk : 0 ≤ k := by linarith
  have he : ∫⁻ g, vol (coord '' (K ∩ g • A)) ∂μ ≤
      ∫⁻ g, (K*A⁻¹).indicator (fun _ => ENNReal.ofReal (k^3)*vol (coord '' A)) g ∂μ := by
    apply lintegral_mono
    intro g
    dsimp only
    by_cases hg : g ∈ K*A⁻¹
    · rw [indicator_of_mem hg]
      have hh := translate_bound hA ha hr (hs hg) hk
      have hu := ENNReal.ofReal_le_ofReal hh
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ k^3),measureReal_def,measureReal_def,
        ENNReal.ofReal_toReal ((hA.smul g).image coord_cont).measure_ne_top,
        ENNReal.ofReal_toReal (hA.image coord_cont).measure_ne_top] at hu
      exact (measure_mono (image_mono inter_subset_right)).trans hu
    · have hh : K ∩ g • A = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx,hx'⟩
        obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hx'
        exact hg (mem_mul.mpr ⟨_,hx,_,inv_mem_inv.mpr hy,mul_inv_cancel_right g y⟩)
      simp [hh,hg]
  rw [lintegral_indicator (hK.mul hA.inv).measurableSet,setLIntegral_const,
    chart_fubini μ hK ((patch_inj hr).mono hki) hA] at he
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hA.image coord_cont).measure_ne_top)
    (measure_ne_top μ _)) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ k^3)] at hu
  rw [← real_inv μ hA]
  exact hu

/-- One common scale factor works for all compact sets in the patch. -/
theorem comparison (hp : 0 < r) (hr : r ≤ 1/2) (hk : 1+4*r ≤ k) :
    ∃ (S : Set SO3) (m : ℝ), 0 < m ∧ S ∈ 𝓝 1 ∧ S ⊆ patch r ∧
      ∀ A : Set SO3, IsCompact A → A ⊆ S →
        m * μ.real A ≤ k^4 * vol.real (coord '' A) ∧
        vol.real (coord '' A) ≤ k^3 * (m * μ.real A) := by
  have hpk : 1 < k := by linarith
  have hpk' : 0 < k := by linarith
  have := Green78Caps.haar μ
  let C := patch (r/2)
  have hC : IsCompact C := (patch_closed _).isCompact
  have hcn : C ∈ 𝓝 1 := patch_nhds (by positivity)
  have hc : 0 < μ.real C := ENNReal.toReal_pos
    (measure_pos_of_mem_nhds μ hcn).ne' (measure_ne_top μ C)
  have hci : C ⊆ interior (patch r) := by
    have hc' : Continuous (fun a : SO3 => ‖a.val-1‖) :=
      (continuous_subtype_val.sub continuous_const).norm
    intro a ha
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset ((isOpen_lt hc' (continuous_const (y := r))).mem_nhds
      (show ‖a.val-1‖ < r from lt_of_le_of_lt ha (by linarith))) (fun _ h => le_of_lt h)
  obtain ⟨U,hU,ho,hu⟩ := hC.exists_isOpen_lt_of_lt (μ := μ) (ENNReal.ofReal (k*μ.real C))
    ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ C)).mpr
      (show μ.real C < k*μ.real C by nlinarith))
  have hu' : μ.real U < k*μ.real C := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ U)).mp hu
  obtain ⟨V,hv,hv'⟩ := compact_open_separated_mul_right hC (ho.inter isOpen_interior)
    (subset_inter hU hci)
  obtain ⟨W,hw,hw',h1⟩ := mem_nhds_iff.mp hv
  obtain ⟨S,hS,hi,hsi,hsp⟩ := symmetric_window (K := 1) isCompact_singleton inv_one hw' 2
    (by rw [one_pow]; exact singleton_subset_iff.mpr h1)
  have hs : (1:SO3) ∈ interior S := hsi (mem_one.mpr rfl)
  have h₁ : (1:SO3) ∈ S := interior_subset hs
  have hss : S ⊆ S^2 := by
    simpa only [pow_one] using pow_subset_pow_right h₁ (show 1 ≤ 2 by norm_num)
  let K := C*S
  have hK := hC.mul hS
  have hCK : C ⊆ K := fun a ha => mem_mul.mpr ⟨a,ha,1,h₁,mul_one _⟩
  have hSK : S ⊆ K := fun a ha => mem_mul.mpr ⟨1,mem_of_mem_nhds hcn,a,ha,one_mul _⟩
  have hki : K ⊆ patch r := (mul_subset_mul_left (hss.trans (hsp.trans hw))).trans
    (hv'.trans (inter_subset_right.trans interior_subset))
  have hpos : 0 < vol.real (coord '' K) := ENNReal.toReal_pos
    ((Metric.isOpen_ball.measure_pos vol (Metric.nonempty_ball.mpr
      (show (0:ℝ) < (r/2)/4 by positivity))).trans_le (measure_mono
        ((coord_open_ball (by positivity) (by linarith)).trans (image_mono hCK)))).ne'
    (hK.image coord_cont).measure_ne_top
  refine ⟨S,vol.real (coord '' K) / μ.real C,div_pos hpos hc,
    mem_interior_iff_mem_nhds.mp hs,hSK.trans hki,?_⟩
  intro A hA ha
  have hsub : K*A⁻¹ ⊆ U ∩ interior (patch r) := by
    have hai := inv_subset_inv.mpr ha
    rw [hi] at hai
    refine (mul_subset_mul_left hai).trans ?_
    unfold K
    rw [mul_assoc,← sq]
    exact (mul_subset_mul_left (hsp.trans hw)).trans hv'
  constructor
  · have hlow := coord_lower μ hK hki hp hr hk hA (ha.trans (hSK.trans hki))
      (hsub.trans (inter_subset_right.trans interior_subset))
    have hm := (measureReal_mono (μ := μ) (hsub.trans inter_subset_left)).trans hu'.le
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hc).mpr
    linarith [mul_le_mul_of_nonneg_left hm (mul_nonneg (pow_nonneg hpk'.le 3)
      (measureReal_nonneg (μ := vol) (s := coord '' A)))]
  · have hhigh := coord_upper μ hK hki hC (hCK.trans hki) hp hr hk hA (mul_subset_mul_left ha)
    rw [div_mul_eq_mul_div,← mul_div_assoc]
    apply (le_div_iff₀ hc).mpr
    linarith

end Green78Cover

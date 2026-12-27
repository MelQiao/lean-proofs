module

public import Transport

/-!
# Local product growth and the open-set conclusion

For a monotone Euclidean transport pairing the sum of the two coordinate
differences controls each difference. Thus the quadratic error of the group
product is a small Lipschitz perturbation *along this pairing*. Use the
Hausdorff volume bound for the inverse on its image, and finally transfer
back to Haar measure with the same normalising constant for all three sets.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set Topology Filter Pointwise Green78Compact Rotation
open scoped Matrix.Norms.Frobenius NNReal ENNReal InnerProductSpace

namespace Green78Cover

attribute [local instance] soTopologicalGroup soSecondCountable Rotation.soCompact

lemma pairing {X Y : Set E} (hx : IsCompact X) (hy : IsCompact Y)
    (hp : 0 < vol X) (hp' : 0 < vol Y) :
    ∃ (S : Set E) (f g : E → E), MapsTo f S X ∧ MapsTo g S Y ∧
      (∀ x ∈ S, ∀ y ∈ S, 0 ≤ ⟪f x-f y,g x-g y⟫_ℝ) ∧
      min (vol X) (vol Y) ≤ vol ((fun x => (1/2:ℝ) • (f x+g x)) '' S) := by
  rcases le_total (vol X) (vol Y) with h|h
  · obtain ⟨S,T,hs,ht,hm,hu⟩ := midpoint_pairing hx hy hp h
    exact ⟨S,id,T,hs,ht,hm,(min_le_left _ _).trans hu⟩
  · obtain ⟨S,T,hs,ht,hm,hu⟩ := midpoint_pairing hy hx hp' h
    refine ⟨S,T,id,ht,hs,fun x hx y hy => ?_,?_⟩
    · rw [real_inner_comm]; exact hm x hx y hy
    · simp only [id_eq,add_comm (T _)]
      exact (min_le_right _ _).trans hu

lemma monotone_norm {x y : E} (h : 0 ≤ ⟪x,y⟫_ℝ) : ‖x‖ + ‖y‖ ≤ 2*‖x+y‖ := by
  have he := norm_add_sq_real x y
  have hx : ‖x‖ ≤ ‖x+y‖ := le_of_sq_le_sq (by nlinarith [sq_nonneg ‖y‖]) (norm_nonneg _)
  have hy : ‖y‖ ≤ ‖x+y‖ := le_of_sq_le_sq (by nlinarith [sq_nonneg ‖x‖]) (norm_nonneg _)
  linarith

variable {A B : Set SO3} {r k : ℝ}

lemma paired_bound (hp : 0 < r) (hr : r ≤ 1/2) (hk : 1 ≤ k) (hd : 8*r*k ≤ k-1)
    {a b x y : SO3} (ha : a ∈ patch r) (hb : b ∈ patch r)
    (hx : x ∈ patch r) (hy : y ∈ patch r)
    (hm : 0 ≤ ⟪coord a-coord x,coord b-coord y⟫_ℝ) :
    ‖(1/2:ℝ) • (coord a+coord b) - (1/2:ℝ) • (coord x+coord y)‖ ≤
      k/2 * ‖coord (a*b)-coord (x*y)‖ := by
  have hu := product_error hr ha hb hx hy
  have ht := norm_sub_norm_le ((coord a+coord b)-(coord x+coord y))
    (coord (a*b)-coord (x*y))
  rw [norm_sub_rev ((coord a+coord b)-(coord x+coord y))] at ht
  let t := ‖(coord a+coord b)-(coord x+coord y)‖
  have he : ‖coord a-coord x‖ + ‖coord b-coord y‖ ≤ 2*t := by
    unfold t
    rw [show coord a+coord b-(coord x+coord y) = (coord a-coord x)+(coord b-coord y) by abel]
    exact monotone_norm hm
  have hf : t - ‖coord (a*b)-coord (x*y)‖ ≤ 4*r*(2*t) :=
    ht.trans (hu.trans (mul_le_mul_of_nonneg_left he (by positivity)))
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  change 1/2*t ≤ _
  have ht' : 0 ≤ t := norm_nonneg _
  linarith [mul_le_mul_of_nonneg_left hf (show 0 ≤ k by linarith),
    mul_le_mul_of_nonneg_right hd ht']

lemma coord_growth (hp : 0 < r) (hr : r ≤ 1/2) (hk : 1 ≤ k) (hd : 8*r*k ≤ k-1)
    (hA : IsCompact A) (hB : IsCompact B) (ha : A ⊆ patch r) (hb : B ⊆ patch r) :
    min (vol.real (coord '' A)) (vol.real (coord '' B)) ≤
      (k/2)^3 * vol.real (coord '' (A*B)) := by
  let X := coord '' A
  let Y := coord '' B
  have hX := hA.image coord_cont
  have hY := hB.image coord_cont
  have hpk : 0 ≤ k := by linarith
  have h₀ : 0 ≤ (k/2)^3 * vol.real (coord '' (A*B)) :=
    mul_nonneg (by positivity) measureReal_nonneg
  by_cases px : 0 < vol X
  · by_cases py : 0 < vol Y
    · obtain ⟨S,f,g,hf,hg,hm,hu⟩ := pairing hX hY px py
      let a := fun x => Function.invFunOn coord A (f x)
      let b := fun x => Function.invFunOn coord B (g x)
      let m := fun x => (1/2:ℝ) • (f x+g x)
      have h₁ (x : E) (hx : x ∈ S) : a x ∈ A ∧ coord (a x) = f x :=
        Function.invFunOn_pos (hf hx)
      have h₂ (x : E) (hx : x ∈ S) : b x ∈ B ∧ coord (b x) = g x :=
        Function.invFunOn_pos (hg hx)
      have hfin : vol (m '' S) ≠ ∞ := by
        have hc : Continuous (fun p : E × E => (1/2:ℝ) • (p.1+p.2)) :=
          (continuous_fst.add continuous_snd).const_smul (1/2:ℝ)
        have hs : m '' S ⊆ (fun p : E × E => (1/2:ℝ) • (p.1+p.2)) '' (X ×ˢ Y) := by
          rintro _ ⟨x,hx,rfl⟩
          exact ⟨(f x,g x),⟨hf hx,hg hx⟩,rfl⟩
        exact ((measure_mono hs).trans_lt ((hX.prod hY).image hc).measure_lt_top).ne
      have hle : min (vol.real X) (vol.real Y) ≤ vol.real (m '' S) := by
        rcases le_total (vol X) (vol Y) with h|h
        · rw [min_eq_left h] at hu
          exact (min_le_left _ _).trans (ENNReal.toReal_mono hfin hu)
        · rw [min_eq_right h] at hu
          exact (min_le_right _ _).trans (ENNReal.toReal_mono hfin hu)
      refine hle.trans (image_volume (f := fun x => coord (a x*b x))
        (by positivity) ?_ ?_ ((hA.mul hB).image coord_cont))
      · intro x hx y hy
        have hh := hm x hx y hy
        rw [← (h₁ x hx).2,← (h₁ y hy).2,← (h₂ x hx).2,← (h₂ y hy).2] at hh
        have he := paired_bound hp hr hk hd (ha (h₁ x hx).1) (hb (h₂ x hx).1)
          (ha (h₁ y hy).1) (hb (h₂ y hy).1) hh
        rw [(h₁ x hx).2,(h₁ y hy).2,(h₂ x hx).2,(h₂ y hy).2] at he
        exact he
      · rintro _ ⟨x,hx,rfl⟩
        exact mem_image_of_mem coord (mul_mem_mul (h₁ x hx).1 (h₂ x hx).1)
    · have h : vol.real Y = 0 := by rw [measureReal_def,nonpos_iff_eq_zero.mp (not_lt.mp py)]; simp
      exact (min_le_right _ _).trans (h.le.trans h₀)
  · have h : vol.real X = 0 := by rw [measureReal_def,nonpos_iff_eq_zero.mp (not_lt.mp px)]; simp
    exact (min_le_left _ _).trans (h.le.trans h₀)

lemma choose_factor {ε : ℝ} (he : 0 < ε) : ∃ k : ℝ, 1 < k ∧ (8-ε)*k^10 ≤ 8 := by
  have hc : Continuous (fun k : ℝ => (8-ε)*k^10) := continuous_const.mul (continuous_id.pow _)
  have hv : ∀ᶠ k : ℝ in 𝓝[>] 1, (8-ε)*k^10 < 8 :=
    ((hc.continuousWithinAt (x := 1) (s := Ioi 1)).eventually
      (gt_mem_nhds (by simp; linarith : (8-ε)*(1:ℝ)^10 < 8)))
  obtain ⟨k,hk',hk⟩ := (hv.and (show ∀ᶠ k : ℝ in 𝓝[>] 1, 1 < k from self_mem_nhdsWithin)).exists
  exact ⟨k,hk,hk'.le⟩

lemma combine_factor {a b c x y z m ε : ℝ} (hm : 0 < m) (hk : 1 < k)
    (he : (8-ε)*k^10 ≤ 8) (hn : 0 ≤ min a b)
    (ha : m*a ≤ k^4*x) (hb : m*b ≤ k^4*y)
    (hu : min x y ≤ (k/2)^3*z) (hc : z ≤ k^3*(m*c)) :
    (8-ε)*min a b ≤ c := by
  have hp : 0 < k := by linarith
  have hl : m*min a b ≤ k^4*min x y := by
    rw [mul_min_of_nonneg _ _ hm.le,mul_min_of_nonneg _ _ (by positivity : 0 ≤ k^4)]
    exact min_le_min ha hb
  have hle := hl.trans (mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_left hc (by positivity))) (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < m*k^10 by positivity)
  linarith [mul_le_mul_of_nonneg_left he (mul_nonneg hm.le hn)]

variable (μ : Measure SO3) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- The minimum form of local Brunn–Minkowski in dimension three. -/
theorem local_growth : LocalGrowth μ := by
  intro ε he _
  obtain ⟨k,hk,he'⟩ := choose_factor he
  have hpk : 0 < k := by linarith
  let r := (k-1)/(8*k)
  have hp : 0 < r := div_pos (by linarith) (by positivity)
  have hr : r ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 8*k)).mpr (by linarith)
  have hd : 8*r*k = k-1 := by unfold r; field_simp
  have hk' : 1+4*r ≤ k := by nlinarith
  obtain ⟨S,m,hm,hS,hsub,hcomp⟩ := comparison μ hp hr hk'
  obtain ⟨W,hw,ho,h1⟩ := mem_nhds_iff.mp hS
  obtain ⟨U,_,hi,hu,huw⟩ := symmetric_window (K := 1) isCompact_singleton inv_one ho 2
    (by rw [one_pow]; exact singleton_subset_iff.mpr h1)
  have hone : (1:SO3) ∈ interior U := hu (mem_one.mpr rfl)
  have hu' : U ⊆ S := by
    have he : U ⊆ U^2 := by
      simpa only [pow_one] using pow_subset_pow_right (interior_subset hone) (show 1 ≤ 2 by norm_num)
    exact he.trans (huw.trans hw)
  refine ⟨interior U,isOpen_interior,hone,fun A B hA hB ha hb => ?_⟩
  have hx : A ⊆ U := ha.trans interior_subset
  have hy := inv_subset_inv.mpr (hb.trans interior_subset)
  rw [hi] at hy
  have hz : A*B⁻¹ ⊆ S := by
    rw [sq] at huw
    exact (mul_subset_mul hx hy).trans (huw.trans hw)
  have hx' := hx.trans hu'
  have hy' := hy.trans hu'
  have hbound := coord_growth hp hr hk.le hd.le hA hB.inv (hx'.trans hsub) (hy'.trans hsub)
  have hby := (hcomp _ hB.inv hy').1
  rw [real_inv μ hB] at hby
  exact combine_factor hm hk he' (le_min measureReal_nonneg measureReal_nonneg)
    (hcomp _ hA hx').1 hby hbound (hcomp _ (hA.mul hB.inv) hz).2

/-- Green 78, with the exact statement at the pinned Formal Conjectures revision. -/
theorem green_78 (μ : Measure SO3)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set SO3, IsOpen A → μ.real A < δ →
      (4 - ε) * μ.real A ≤ μ.real (A * A) := by
  exact green_of_local μ (local_growth μ)

end Green78Cover

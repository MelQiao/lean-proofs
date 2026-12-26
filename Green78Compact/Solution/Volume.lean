module

public import Solution.Kemperman
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!
# Measuring the balls of the translated-overlap pseudometric

For a set with near-minimal doubling, intersecting two translates produces a
smaller set with near-minimal product growth against the original set. Its
difference set fits inside a loss ball, so Kemperman's inequality gives a
lower estimate for every radius. Integrating the volumes recovers exactly
the square of the original measure, which also gives an upper estimate.
-/

@[expose] public section

open MeasureTheory Pointwise Topology Filter Set
namespace Green78Compact

variable {G : Type*} [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [Group G] [IsTopologicalGroup G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

variable {A B : Set G}

omit [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [IsTopologicalGroup G] in
lemma translate_mul (x : G) (X Y : Set G) : (x • X) * Y = x • (X * Y) := by
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hz
    obtain ⟨w,hw,rfl⟩ := mem_smul_set.mp hu
    exact mem_smul_set.mpr ⟨_, mul_mem_mul hw hv, (mul_assoc x w v).symm⟩
  · intro hz
    obtain ⟨u,hu,rfl⟩ := mem_smul_set.mp hz
    obtain ⟨w,hw,v,hv,rfl⟩ := mem_mul.mp hu
    exact mem_mul.mpr ⟨_, mem_smul_set.mpr ⟨w,hw,rfl⟩,v,hv, mul_assoc x w v⟩

omit [SecondCountableTopology G] in
lemma loss_subset (hA : IsCompact A) {t : ℝ} (h : μ.real (B * A) ≤ μ.real A + t) :
    B⁻¹ * B ⊆ {x | loss μ A x ≤ t} := by
  intro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hz
  have hsub : u⁻¹ • A ∪ v • A ⊆ B * A :=
    union_subset (smul_set_subset_smul (Set.mem_inv.mp hu)) (smul_set_subset_smul hv)
  have huA : u⁻¹ • A ∪ v • A = u⁻¹ • (A ∪ (u * v) • A) := by
    rw [smul_set_union, smul_smul, inv_mul_cancel_left]
  have hm := (measureReal_mono (μ := μ) hsub).trans h
  rw [huA, real_smul, union_real μ hA] at hm
  exact le_of_add_le_add_left hm

variable [ConnectedSpace G]

lemma kemperman (hA : IsCompact A) (hB : IsCompact B)
    (ha : 0 < μ.real A) (hb : 0 < μ.real B) (hs : μ.real (A * B) ≤ 1 / 2) :
    μ.real A + μ.real B ≤ μ.real (A * B) := by
  rw [← real_inv μ hA] at ha
  have hh := kemperman_inv μ hA.inv hB ha hb (by simpa using hs)
  simpa only [inv_inv, real_inv μ hA] using hh

lemma near_intersection (hA : IsCompact A) (ha : 0 < μ.real A)
    (hs : μ.real (A * A) ≤ 1 / 4) (x : G) :
    μ.real ((A ∩ x • A) * A) ≤ μ.real (A ∩ x • A) + μ.real A +
      2 * (μ.real (A * A) - 2 * μ.real A) := by
  have hu : μ.real ((A ∪ x • A) * A) ≤ 1 / 2 := by
    rw [union_mul, translate_mul]
    apply (measureReal_union_le _ _).trans
    rw [real_smul]
    linarith
  have hk := kemperman μ (hA.union (hA.smul x)) hA
    (ha.trans_le (measureReal_mono subset_union_left)) ha hu
  rw [union_mul,translate_mul] at hk
  have hi : (A ∩ x • A) * A ⊆ A * A ∩ x • (A * A) := by
    rw [← translate_mul]
    exact subset_inter (mul_subset_mul_right inter_subset_left)
      (mul_subset_mul_right inter_subset_right)
  have e := measureReal_union_add_inter (μ := μ) (s := A) (hA.smul x).measurableSet
  have e' := measureReal_union_add_inter (μ := μ) (s := A * A)
    ((hA.mul hA).smul x).measurableSet
  rw [real_smul] at e e'
  linarith [measureReal_mono (μ := μ) hi]

/-- If the doubling constant barely exceeds two, every intermediate loss ball contains
the difference set of a nearly critical intersection of two translates. -/
theorem ball_lower (hA : IsCompact A) (ha : 0 < μ.real A)
    (hs : μ.real A < 1 / 10 ^ 12)
    (hd : μ.real (A * A) ≤ (2 + 1 / 10 ^ 12) * μ.real A)
    {t : ℝ} (ht : t ≤ μ.real A) :
    2 * t - μ.real A / 10 ^ 10 ≤ μ.real {x | loss μ A x ≤ t} := by
  by_cases ht0 : t ≤ μ.real A / 10 ^ 11
  · exact le_trans (by linarith) measureReal_nonneg
  let r := t - 2 * μ.real A / 10 ^ 12
  have hr : μ.real A ^ 2 < r := by unfold r; nlinarith
  have hp : 0 < r := (sq_nonneg _).trans_lt hr
  have ht1 : r ≤ μ.real A := by unfold r; linarith
  obtain ⟨g,hg⟩ := exists_large_loss μ hA
    (show μ.real A - r < μ.real A - μ.real A ^ 2 by linarith)
  obtain ⟨x,hx⟩ := intermediate_value_univ (1 : G) g (continuous_loss μ hA)
    (show μ.real A - r ∈ Icc _ _ from ⟨by rw [loss_one]; linarith, hg.le⟩)
  let F := A ∩ x • A
  have hF : IsCompact F := hA.inter (hA.smul x)
  have he : μ.real F = r := sub_right_inj.mp hx
  have hprod : μ.real (F * A) ≤ μ.real A + t := by
    apply (near_intersection μ hA ha (by linarith) x).trans
    change μ.real F + _ + _ ≤ _
    rw [he]
    unfold r
    linarith
  refine le_trans ?_ (measureReal_mono (μ := μ) (loss_subset μ hA hprod))
  by_cases hFF : μ.real (F⁻¹ * F) ≤ 1 / 2
  · have key := kemperman_inv μ hF hF (by rwa [he]) (by rwa [he]) hFF
    rw [he] at key
    unfold r at key
    linarith
  · linarith

omit [ConnectedSpace G] in
lemma ball_integral (hA : IsCompact A) :
    ∫ t in Ioc 0 (μ.real A), μ.real {x | loss μ A x ≤ μ.real A - t} = μ.real A ^ 2 := by
  let f := fun x : G => μ.real (A ∩ x • A)
  have hf : Continuous f := by
    have : f = fun x => μ.real A - loss μ A x := by ext; simp [f, loss]
    rw [this]
    exact continuous_const.sub (continuous_loss μ hA)
  have fn : 0 ≤ᵐ[μ] f := Eventually.of_forall fun _ => measureReal_nonneg
  have fb : f ≤ᵐ[μ] (fun _ => μ.real A) :=
    Eventually.of_forall fun _ => measureReal_mono inter_subset_left
  have fi : Integrable f μ := (integrable_const (μ.real A)).mono' hf.aestronglyMeasurable (by
    filter_upwards [fn,fb] with x hx hx'
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f x from hx)] using hx')
  have eq (t : ℝ) : {x | loss μ A x ≤ μ.real A - t} = {x | t ≤ f x} := by
    ext x
    simp only [mem_ofPred_eq, loss, f, sub_le_sub_iff_left]
  simp_rw [eq]
  rw [← fi.integral_eq_integral_Ioc_meas_le fn fb,
    integral_eq_lintegral_of_nonneg_ae fn hf.aestronglyMeasurable]
  have ofr (x : G) : ENNReal.ofReal (f x) = μ (A ∩ x • A) :=
    ENNReal.ofReal_toReal (measure_ne_top μ _)
  simp_rw [ofr]
  rw [avg μ hA hA.measurableSet, ENNReal.toReal_mul]
  change μ.real A * μ.real A⁻¹ = _
  rw [real_inv μ hA, sq]

/-- A pointwise excess over the linear profile persists to the right by monotonicity.
The integral of that excess cannot exceed the known deficit on the whole interval. -/
lemma profile_bound {m r : ℝ} (hm : 0 < m) (hr : 0 ≤ r) (hr' : r ≤ m / 2)
    (f : ℝ → ℝ) (hf : Antitone f) (hb : ∀ t, f t ∈ Icc 0 1)
    (hl : ∀ t ∈ Ioc 0 m, 2 * (m - t) - m / 10 ^ 10 ≤ f t)
    (he : ∫ t in Ioc 0 m, f t = m ^ 2) : f (m - r) ≤ 2 * r + m / 10000 := by
  by_contra! h
  let U := Ioc (m - r - m / 40000) (m - r)
  let g := fun t : ℝ => (2 * m - m / 10 ^ 10) - 2 * t
  have hg : Continuous g := continuous_const.sub (continuous_const.mul continuous_id)
  have gi : IntegrableOn g (Ioc 0 m) := hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ci : IntegrableOn (fun _ : ℝ => m / 20000) (Ioc 0 m) := integrableOn_const (by simp)
  have fi : IntegrableOn f (Ioc 0 m) := by
    apply (integrableOn_const (C := (1:ℝ)) (s := Ioc 0 m) (μ := volume) (by simp)).mono'
      hf.measurable.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hb x).1] using (hb x).2
  have hU : MeasurableSet U := measurableSet_Ioc
  have hU' : U ⊆ Ioc 0 m := Ioc_subset_Ioc (by linarith) (by linarith)
  have hi := setIntegral_mono_on (gi.add (ci.indicator hU)) fi measurableSet_Ioc (by
    intro t ht
    simp only [Pi.add_apply, g]
    by_cases hu : t ∈ U
    · rw [indicator_of_mem hu]
      have := hf hu.2
      have hu' : m - r - m / 40000 < t := hu.1
      linarith
    · rw [indicator_of_notMem hu]
      linarith [hl t ht])
  have ig : ∫ t in Ioc 0 m, g t = m ^ 2 - m ^ 2 / 10 ^ 10 := by
    unfold g
    rw [← intervalIntegral.integral_of_le hm.le, intervalIntegral.integral_sub
      intervalIntegrable_const (show IntervalIntegrable (fun t : ℝ => 2 * t) volume 0 m from
        (continuous_const.mul continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
    ring
  simp only [Pi.add_apply] at hi
  rw [integral_add gi (ci.indicator hU), ig, he, setIntegral_indicator hU,
    inter_eq_self_of_subset_right hU', setIntegral_const, smul_eq_mul] at hi
  unfold U at hi
  rw [Real.volume_real_Ioc, max_eq_left (by linarith)] at hi
  nlinarith

theorem ball_upper (hA : IsCompact A) (ha : 0 < μ.real A)
    (hs : μ.real A < 1 / 10 ^ 12)
    (hd : μ.real (A * A) ≤ (2 + 1 / 10 ^ 12) * μ.real A)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ μ.real A / 2) :
    μ.real {x | loss μ A x ≤ r} ≤ 2 * r + μ.real A / 10000 := by
  have h := profile_bound ha hr hr' (fun t => μ.real {x | loss μ A x ≤ μ.real A - t})
    (fun _ _ h => measureReal_mono fun _ hx => le_trans hx (sub_le_sub_left h _))
    (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩)
    (fun _ h => ball_lower μ hA ha hs hd (sub_le_self _ h.1.le)) (ball_integral μ hA)
  simpa only [sub_sub_cancel] using h

end Green78Compact

module

public import Annulus
public import Reduction

/-!
# Uniform doubling above two for measurable subsets of SO(3)

Target: Green78.green_78, FormalConjectures/GreensOpenProblems/78.lean at
685248b9d6c7d694d8f07fa39723ebd7d4c32768. This is a partial estimate.

We use the overlap loss of Jing and Tran (arXiv:2006.01824, Proposition 7.1)
and the integral identity in Green78Compact/Solution/Volume.lean. Kemperman's
inequality propagates a volume excess to all sufficiently large radii, giving
a linear error bound in place of the square-root loss from monotonicity.
-/

@[expose] public section

open MeasureTheory Pointwise Topology Filter Set Green78Compact

namespace Green78Open

section
variable {G : Type*} [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [Group G] [IsTopologicalGroup G] [ConnectedSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {A : Set G} {t : ℝ}

/-- Intersections with a translate have arbitrarily prescribed intermediate mass.
The product estimate on the intersection puts its entire difference set in a ball. -/
lemma lower_volume (hA : IsCompact A) (ht : 0 < t) (hm : μ.real A = 320*t)
    (hs : μ.real A < 1 / 10000) (hd : μ.real (A*A) ≤ 2 * μ.real A + t)
    (r : ℝ) (hr : r ≤ 320*t) :
    2*r - 41*t/10 ≤ μ.real {x | loss μ A x ≤ r} := by
  by_cases hsmall : r ≤ 41*t/20
  · exact le_trans (by linarith) measureReal_nonneg
  let s := r - 2*t
  have hex : μ.real A ^ 2 < s := by
    unfold s
    have hp : 0 < μ.real A := by linarith
    nlinarith [mul_lt_mul_of_pos_right hs hp]
  have hp : 0 < s := (sq_nonneg _).trans_lt hex
  have hle : s ≤ μ.real A := by unfold s; linarith
  obtain ⟨g,hg⟩ := exists_large_loss μ hA
    (show μ.real A - s < μ.real A - μ.real A ^ 2 by linarith)
  obtain ⟨x,hx⟩ := intermediate_value_univ (1 : G) g (continuous_loss μ hA)
    (show μ.real A - s ∈ Icc _ _ from ⟨by rw [loss_one]; linarith, hg.le⟩)
  let F := A ∩ x • A
  have hF : IsCompact F := hA.inter (hA.smul x)
  have he : μ.real F = s := sub_right_inj.mp hx
  have hprod : μ.real (F*A) ≤ μ.real A + r := by
    apply (near_intersection μ hA (by linarith) (by linarith) x).trans
    change μ.real F + _ + _ ≤ _
    rw [he]
    unfold s
    linarith
  refine le_trans ?_ (measureReal_mono (μ := μ) (loss_subset μ hA hprod))
  by_cases hFF : μ.real (F⁻¹ * F) ≤ 1 / 2
  · have key := kemperman_inv μ hF hF (by rwa [he]) (by rwa [he]) hFF
    rw [he] at key
    unfold s at key
    linarith
  · linarith

variable [CompactSpace G]

/-- An excess at radius r persists at radius x by adding the ball of
radius x − r, provided that ball has positive measure. -/
lemma propagate (d : Length G) (hc : Continuous d.L) (ht : 0 < t) (hs : 320*t < 1/10000)
    (hl : ∀ r : ℝ, r ≤ 320*t → 2*r - 41*t/10 ≤ μ.real (d.ball r))
    {r : ℝ} (hr : 0 ≤ r) (he : 2*r + 14*t < μ.real (d.ball r))
    {x : ℝ} (hx : r + 3*t ≤ x) (hm : x ≤ 320*t) :
    2*x - 41*t/10 + 14*t ≤ μ.real (d.ball x) := by
  have hk (u : ℝ) : IsCompact (d.ball u) := (isClosed_le hc continuous_const).isCompact
  have hsub : d.ball r * d.ball (x-r) ⊆ d.ball x := by
    rintro z ⟨a, ha, b, hb, rfl⟩
    change d.L a ≤ r at ha
    change d.L b ≤ x-r at hb
    change d.L _ ≤ _
    linarith [d.mul a b]
  have hu := measureReal_mono (μ := μ) hsub
  have hlo := hl (x-r) (by linarith)
  by_cases hh : μ.real (d.ball r * d.ball (x-r)) ≤ 1/2
  · have hsum := kemperman μ (hk r) (hk (x-r)) (by linarith) (by linarith) hh
    linarith
  · linarith

/-- Layer cake leaves insufficient room for the propagated excess. -/
lemma integral_test {t : ℝ} (ht : 0 < t)
    (f : ℝ → ℝ) (hf : Antitone f) (hb : ∀ x, f x ∈ Icc 0 1)
    (hl : ∀ x ∈ Ioc 0 (320*t), 2*(320*t-x) - 41*t/10 ≤ f x)
    (hex : ∀ x ∈ Ioc 0 (97*t), 2*(320*t-x) - 41*t/10 + 14*t ≤ f x)
    (he : ∫ x in Ioc 0 (320*t), f x = (320*t)^2) : False := by
  let U := Ioc 0 (97*t)
  let g := fun x : ℝ => (2*(320*t) - 41*t/10) - 2*x
  have hg : Continuous g := continuous_const.sub (continuous_const.mul continuous_id)
  have gi : IntegrableOn g (Ioc 0 (320*t)) := hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ci : IntegrableOn (fun _ : ℝ => 14*t) (Ioc 0 (320*t)) := integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have fi : IntegrableOn f (Ioc 0 (320*t)) := by
    apply (integrableOn_const (C := (1:ℝ)) (s := Ioc 0 (320*t)) (μ := volume) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      hf.measurable.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hb x).1] using (hb x).2
  have hU : MeasurableSet U := measurableSet_Ioc
  have hU' : U ⊆ Ioc 0 (320*t) := Ioc_subset_Ioc le_rfl (by linarith)
  have hi := setIntegral_mono_on (gi.add (ci.indicator hU)) fi measurableSet_Ioc (by
    intro x hx
    simp only [Pi.add_apply, g]
    by_cases hu : x ∈ U
    · rw [indicator_of_mem hu]
      linarith [hex x hu]
    · rw [indicator_of_notMem hu]
      linarith [hl x hx])
  have ig : ∫ x in Ioc 0 (320*t), g x = (320*t)^2 - (41*t/10)*(320*t) := by
    unfold g
    rw [← intervalIntegral.integral_of_le (by positivity : 0 ≤ 320*t),
      intervalIntegral.integral_sub intervalIntegrable_const
        (show IntervalIntegrable (fun x : ℝ => 2*x) volume 0 (320*t) from
          (continuous_const.mul continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
    ring
  simp only [Pi.add_apply] at hi
  rw [integral_add gi (ci.indicator hU), ig, he, setIntegral_indicator hU,
    inter_eq_self_of_subset_right hU', setIntegral_const, smul_eq_mul] at hi
  unfold U at hi
  rw [Real.volume_real_Ioc, max_eq_left (by linarith)] at hi
  nlinarith

theorem compact_expansion (p : Length.Sweep G) (hA : IsCompact A)
    (ha : 0 < μ.real A) (hs : μ.real A < 1/10000) :
    (2 + 1/320) * μ.real A < μ.real (A*A) := by
  by_contra! hd
  let t := μ.real A / 320
  have ht : 0 < t := by unfold t; positivity
  have hm : μ.real A = 320*t := by unfold t; ring
  let d : Length G := ⟨loss μ A, loss_one μ A, loss_inv μ A, loss_mul_le μ hA⟩
  have hc : Continuous d.L := continuous_loss μ hA
  have hl : ∀ r : ℝ, r ≤ 320*t → 2*r - 41*t/10 ≤ μ.real (d.ball r) :=
    lower_volume μ hA ht hm hs (by linarith)
  have hbig : ∃ x, 300*t < d.L x :=
    exists_large_loss μ hA (by nlinarith [mul_lt_mul_of_pos_right hs ha])
  refine Length.Bounds.impossible (μ := μ) ⟨ht, by linarith, hc, hl, ?_⟩ p hbig
  intro r hr hr'
  by_contra! he
  have hi : ∫ x in Ioc 0 (320*t), μ.real (d.ball (320*t-x)) = (320*t)^2 := by
    rw [← hm]
    exact ball_integral μ hA
  apply integral_test ht (fun x => μ.real (d.ball (320*t-x)))
    (fun _ _ h => measureReal_mono fun _ hx => le_trans hx (sub_le_sub_left h _))
    (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩)
    (fun _ h => hl _ (sub_le_self _ h.1.le)) _ hi
  intro x hx
  apply propagate μ d hc ht (by linarith) hl hr he
  · linarith [hx.2]
  · linarith [hx.1]

end

attribute [local instance] Green78Compact.soTopologicalGroup Green78Compact.soSecondCountable
  Rotation.soCompact Rotation.soConnected

variable (μ : Measure Green78Open.SO3) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem measurable_expansion {A : Set Green78Open.SO3} (hA : MeasurableSet A)
    (hs : μ.real A < 1/10000) :
    (2 + 1/320) * μ.real A ≤ μ.real (A*A) :=
  measurable_of_compact μ (by norm_num)
    (fun _ hk hp hu => (compact_expansion μ rotationSweep hk hp hu).le) hA hs

/-- The range established here with a single threshold for all open sets. -/
theorem open_expansion (ε : ℝ) (hε : 2 - 1/320 ≤ ε) :
    ∀ A : Set Green78Open.SO3, IsOpen A → μ.real A < 1/10000 →
      (4 - ε) * μ.real A ≤ μ.real (A*A) := by
  intro A hA hs
  exact (mul_le_mul_of_nonneg_right (by linarith : 4 - ε ≤ 2 + 1/320)
    measureReal_nonneg).trans (measurable_expansion μ hA.measurableSet hs)

end Green78Open

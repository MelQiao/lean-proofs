module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Translated overlaps and Kemperman's inequality

We work with compact subsets of a second countable connected Hausdorff group.
The loss function is the distance to the identity in the pseudometric of
Jing and Tran, arXiv:2006.01824, Proposition 7.1. We prove the small-product
case of Kemperman's inequality by applying the two transforms to a pair of sets.
A strictly convex perturbation of the sum of their measures ensures that one
transform makes a definite gain.
-/

@[expose] public section

open MeasureTheory Pointwise Topology Filter Set
namespace Green78Compact

variable {G : Type*} [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [Group G] [IsTopologicalGroup G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
variable {A B : Set G}

omit [T2Space G] [SecondCountableTopology G] [IsProbabilityMeasure μ] in
lemma real_smul (x : G) (A : Set G) : μ.real (x • A) = μ.real A := by
  simp only [measureReal_def, measure_smul]

/-- A double counting identity for translates. -/
lemma avg (hA : IsCompact A) (hB : MeasurableSet B) :
    ∫⁻ x, μ (B ∩ x • A) ∂μ = μ B * μ A⁻¹ := by
  let S : Set (G × G) := {p | p.2 ∈ B ∧ p.1⁻¹ * p.2 ∈ A}
  have hS : MeasurableSet S := (hB.preimage measurable_snd).inter
    (hA.measurableSet.preimage (measurable_fst.inv.mul measurable_snd))
  have hleft (x : G) : Prod.mk x ⁻¹' S = B ∩ x • A := by
    ext y
    simp only [S, mem_preimage, mem_ofPred_eq, mem_inter_iff, mem_smul_set_iff_inv_smul_mem,
      smul_eq_mul]
  have hright (y : G) :
      μ ((fun x => (x, y)) ⁻¹' S) = B.indicator (fun _ => μ A⁻¹) y := by
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      have : (fun x => (x, y)) ⁻¹' S = y • A⁻¹ := by
        ext x
        simp [S, hy, mem_smul_set_iff_inv_smul_mem]
      rw [this, measure_smul]
    · rw [indicator_of_notMem hy]
      simp [S, hy]
  have e := (Measure.prod_apply (μ := μ) (ν := μ) hS).symm.trans
    (Measure.prod_apply_symm hS)
  simp_rw [hleft, hright] at e
  rw [e, lintegral_indicator hB, setLIntegral_const, mul_comm]

lemma real_inv (hA : IsCompact A) : μ.real A⁻¹ = μ.real A := by
  have h : μ A = μ A⁻¹ := by
    simpa only [univ_inter, measure_smul, lintegral_const, measure_univ, mul_one, one_mul]
      using avg μ hA MeasurableSet.univ
  simp only [measureReal_def, h]

def loss (μ : Measure G) (A : Set G) (x : G) : ℝ := μ.real A - μ.real (A ∩ x • A)

omit [TopologicalSpace G] [T2Space G] [BorelSpace G] [SecondCountableTopology G]
  [IsTopologicalGroup G] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] in
theorem loss_one (A : Set G) : loss μ A 1 = 0 := by simp [loss]

omit [T2Space G] [SecondCountableTopology G] [IsProbabilityMeasure μ] in
theorem loss_inv (A : Set G) (x : G) : loss μ A x⁻¹ = loss μ A x := by
  simp only [loss, measureReal_def, measure_inter_inv_smul, inter_comm (x • A)]

omit [SecondCountableTopology G] in
theorem loss_mul_le (hA : IsCompact A) (x y : G) :
    loss μ A (x * y) ≤ loss μ A x + loss μ A y := by
  have e := measureReal_union_add_inter (μ := μ) (s := A ∩ x • A)
    ((hA.smul x).inter (hA.smul (x * y))).measurableSet
  have hu : μ.real ((A ∩ x • A) ∪ (x • A ∩ (x * y) • A)) ≤ μ.real (x • A) :=
    measureReal_mono (union_subset inter_subset_right inter_subset_left)
  have hi : μ.real ((A ∩ x • A) ∩ (x • A ∩ (x * y) • A)) ≤ μ.real (A ∩ (x * y) • A) :=
    measureReal_mono (fun _ h => ⟨h.1.1, h.2.2⟩)
  have eq : μ.real (x • A ∩ (x * y) • A) = μ.real (A ∩ y • A) := by
    rw [← smul_smul, ← smul_set_inter, real_smul]
  rw [real_smul] at hu
  unfold loss
  linarith

theorem continuous_loss (hA : IsCompact A) : Continuous (loss μ A) := by
  have ht : Tendsto (loss μ A) (𝓝 1) (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall fun x => lt_of_lt_of_le ha
        (sub_nonneg.mpr (measureReal_mono inter_subset_left))
    intro b hb
    obtain ⟨U, hAU, ho, hU⟩ := A.exists_isOpen_lt_add (measure_ne_top μ A)
      (ENNReal.ofReal_pos.mpr hb).ne'
    obtain ⟨V,hV,hVA⟩ := compact_open_separated_mul_left hA ho hAU
    filter_upwards [hV] with g hg
    have sub : A ∪ g • A ⊆ U := union_subset hAU ((smul_set_subset_smul hg).trans hVA)
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top μ U)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ A, ENNReal.ofReal_ne_top⟩)).mpr hU
    rw [ENNReal.toReal_add (measure_ne_top μ A) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb.le] at h
    have hu : μ.real U < μ.real A + b := h
    have he := measureReal_union_add_inter (μ := μ) (s := A) (hA.smul g).measurableSet
    rw [real_smul] at he
    unfold loss
    linarith [measureReal_mono (μ := μ) sub]
  apply continuous_iff_continuousAt.mpr
  intro x
  have h : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    have hc : Continuous fun y : G => x⁻¹ * y := continuous_const.mul continuous_id
    simpa only [inv_mul_cancel] using hc.tendsto x
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(ht.comp h).eventually (gt_mem_nhds hε)] with y hy
  change loss μ A (x⁻¹ * y) < ε at hy
  rw [Real.dist_eq, abs_lt]
  have hxy := loss_mul_le μ hA x (x⁻¹ * y)
  have hyx := loss_mul_le μ hA y (y⁻¹ * x)
  rw [mul_inv_cancel_left] at hxy hyx
  rw [← loss_inv μ A (y⁻¹ * x), mul_inv_rev, inv_inv] at hyx
  constructor <;> linarith

theorem exists_large_loss (hA : IsCompact A) {t : ℝ}
    (ht : t < μ.real A - μ.real A ^ 2) : ∃ x, t < loss μ A x := by
  by_contra! h
  have key : ∫⁻ _ : G, ENNReal.ofReal (μ.real A - t) ∂μ ≤ ∫⁻ x, μ (A ∩ x • A) ∂μ := by
    apply lintegral_mono
    intro x
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr
    change μ.real A - t ≤ μ.real (A ∩ x • A)
    specialize h x
    unfold loss at h
    linarith
  rw [lintegral_const, measure_univ, mul_one, avg μ hA hA.measurableSet] at key
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)) key
  rw [ENNReal.toReal_ofReal (by nlinarith [sq_nonneg (μ.real A)]), ENNReal.toReal_mul] at hh
  change μ.real A - t ≤ μ.real A * μ.real A⁻¹ at hh
  rw [real_inv μ hA] at hh
  nlinarith

omit [TopologicalSpace G] [T2Space G] [BorelSpace G] [SecondCountableTopology G]
  [Group G] [IsTopologicalGroup G] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] in
lemma ne_of_pos {X : Set G} (h : 0 < μ.real X) : X.Nonempty := by
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn] at h
  simp at h

lemma flip (hA : IsCompact A) (hB : IsCompact B) :
    μ.real (A⁻¹ * B) = μ.real (B⁻¹ * A) := by
  rw [← real_inv μ (hA.inv.mul hB)]
  have inc (X Y : Set G) : (X⁻¹ * Y)⁻¹ ⊆ Y⁻¹ * X := by
    intro z hz
    obtain ⟨u,hu,v,hv,eq⟩ := mem_mul.mp (mem_inv.mp hz)
    have : v⁻¹ * u⁻¹ = z := by rw [← mul_inv_rev, eq, inv_inv]
    exact mem_mul.mpr ⟨_, inv_mem_inv.mpr hv, _, mem_inv.mp hu, this⟩
  have : (A⁻¹ * B)⁻¹ = B⁻¹ * A := by
    refine Subset.antisymm (inc _ _) ?_
    intro z hz
    apply Set.mem_inv.mpr
    exact inc _ _ (inv_mem_inv.mpr hz)
  rw [this]

omit [T2Space G] [SecondCountableTopology G] in
lemma right_bound (ha : A.Nonempty) :
    μ.real B ≤ μ.real (A⁻¹ * B) := by
  obtain ⟨a,ha⟩ := ha
  rw [← real_smul μ a⁻¹ B]
  exact measureReal_mono (smul_set_subset_smul (inv_mem_inv.mpr ha))

omit [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [IsTopologicalGroup G] in
lemma transform (x : G) : (A ∩ x • A)⁻¹ * (B ∪ x • B) ⊆ A⁻¹ * B := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
  rcases hb with hb | hb
  · exact mul_mem_mul (mem_inv.mpr (mem_inv.mp ha).1) hb
  · obtain ⟨u,hu,eu⟩ := mem_smul_set.mp (mem_inv.mp ha).2
    obtain ⟨v,hv,rfl⟩ := mem_smul_set.mp hb
    refine mem_mul.mpr ⟨u⁻¹, inv_mem_inv.mpr hu, v,hv, ?_⟩
    have h : a = (x * u)⁻¹ := by rw [← smul_eq_mul, eu, inv_inv]
    rw [h, smul_eq_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

omit [SecondCountableTopology G] in
lemma union_real (hA : IsCompact A) (x : G) :
    μ.real (A ∪ x • A) = μ.real A + loss μ A x := by
  have e := measureReal_union_add_inter (μ := μ) (s := A) (hA.smul x).measurableSet
  rw [real_smul] at e
  unfold loss
  linarith

lemma energy_step (a b p q c : ℝ) (hc : 0 < c) (heq : p + q = c) :
    let F := fun x y : ℝ => x + y + c * (x ^ 2 + y ^ 2)
    F a b + c ^ 3 / 2 ≤ F (a - p) (b + q) ∨
    F a b + c ^ 3 / 2 ≤ F (b - q) (a + p) := by
  dsimp
  by_contra! h
  have h0 := mul_nonneg hc.le (sq_nonneg (p - q))
  have h1 : c ^ 3 = c * (p + q) ^ 2 := by rw [heq]; ring
  linarith

variable [ConnectedSpace G]

/-- Kemperman's inequality for compact sets with small product, by a convex perturbation
of the sum of the two measures. -/
theorem kemperman_inv (hA : IsCompact A) (hB : IsCompact B)
    (ha : 0 < μ.real A) (hb : 0 < μ.real B) (hs : μ.real (A⁻¹ * B) ≤ 1 / 2) :
    μ.real A + μ.real B ≤ μ.real (A⁻¹ * B) := by
  by_contra! h
  let m := μ.real (A⁻¹ * B)
  let c := (μ.real A + μ.real B - m) / 5
  have hc : 0 < c := by unfold c m; linarith
  let F := fun x y : ℝ => x + y + c * (x ^ 2 + y ^ 2)
  have bound (s : Set G) : c * μ.real s ^ 2 ≤ c := by
    have hu : μ.real s ≤ 1 := measureReal_le_one
    have hl : 0 ≤ μ.real s := measureReal_nonneg
    exact mul_le_of_le_one_right hc.le (by nlinarith)
  have step (n : ℕ) : ∃ X Y : Set G, IsCompact X ∧ IsCompact Y ∧
      0 < μ.real X ∧ 0 < μ.real Y ∧ μ.real (X⁻¹ * Y) ≤ m ∧
      m + 5 * c + n * (c ^ 3 / 2) ≤ F (μ.real X) (μ.real Y) := by
    induction n with
    | zero =>
      refine ⟨A,B,hA,hB,ha,hb,le_rfl,?_⟩
      have hn : 0 ≤ c * (μ.real A ^ 2 + μ.real B ^ 2) := by positivity
      have eq : m + 5 * c = μ.real A + μ.real B := by unfold c; ring
      unfold F
      simp only [Nat.cast_zero, zero_mul]
      linarith
    | succ n ih =>
      obtain ⟨X,Y,hX,hY,hx,hy,hxy,hF⟩ := ih
      have hu := (right_bound μ (B := Y) (ne_of_pos μ hx)).trans hxy
      have hv := (right_bound μ (B := X) (ne_of_pos μ hy)).trans
        ((flip μ hX hY).symm.le.trans hxy)
      have hn : 0 ≤ (n : ℝ) * (c ^ 3 / 2) := by positivity
      have hsum : m + 3 * c ≤ μ.real X + μ.real Y := by
        unfold F at hF
        linarith [bound X, bound Y]
      have hex : c < μ.real X - μ.real X ^ 2 := by
        have : μ.real X ≤ 1 / 2 := hv.trans hs
        nlinarith
      obtain ⟨a,ha⟩ := exists_large_loss μ hX hex
      have hy0 (z : G) : 0 ≤ loss μ Y z := sub_nonneg.mpr (measureReal_mono inter_subset_left)
      obtain ⟨x,he⟩ := intermediate_value_univ (1 : G) a
        ((continuous_loss μ hX).add (continuous_loss μ hY))
        (show c ∈ Icc _ _ from ⟨by simpa only [Pi.add_apply,loss_one,add_zero] using hc.le,
          by rw [Pi.add_apply]; linarith [hy0 a]⟩)
      rw [Pi.add_apply] at he
      have hx0 : 0 ≤ loss μ X x := sub_nonneg.mpr (measureReal_mono inter_subset_left)
      have hiX : 0 < μ.real (X ∩ x • X) := by
        have hm : 0 < μ.real X - loss μ X x := by linarith [hy0 x]
        simpa [loss] using hm
      have hiY : 0 < μ.real (Y ∩ x • Y) := by
        have hm : 0 < μ.real Y - loss μ Y x := by linarith
        simpa [loss] using hm
      have hstep : m + 5 * c + (↑(n + 1) : ℝ) * (c ^ 3 / 2) ≤
          F (μ.real X) (μ.real Y) + c ^ 3 / 2 := by
        push_cast
        linarith
      rcases energy_step (μ.real X) (μ.real Y) _ _ c hc he with h1 | h2
      · refine ⟨_,_,hX.inter (hX.smul x), hY.union (hY.smul x),hiX,
          hy.trans_le (measureReal_mono subset_union_left),
          (measureReal_mono (transform x)).trans hxy, ?_⟩
        rw [union_real μ hY]
        simpa only [loss, sub_sub_cancel] using hstep.trans h1
      · refine ⟨_,_,hY.inter (hY.smul x), hX.union (hX.smul x),hiY,
          hx.trans_le (measureReal_mono subset_union_left),
          (measureReal_mono (transform x)).trans ((flip μ hX hY).symm.le.trans hxy), ?_⟩
        rw [union_real μ hX]
        simpa only [loss, sub_sub_cancel] using hstep.trans h2
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / (c ^ 3 / 2))
  obtain ⟨X,Y,_,_,_,_,_,hf⟩ := step n
  have hn' := (div_lt_iff₀ (by positivity : 0 < c ^ 3 / 2)).mp hn
  have hm : 0 ≤ m := measureReal_nonneg
  unfold F at hf
  linarith [bound X, bound Y, show μ.real X ≤ 1 from measureReal_le_one,
    show μ.real Y ≤ 1 from measureReal_le_one]
end Green78Compact

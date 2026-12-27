module

public import Height

/-!
# Sharp doubling for small unions of double cosets of axis rotations

This is a case of Green78.green_78.variants.strong_breuillard_green at
685248b9d6c7d694d8f07fa39723ebd7d4c32768 and Jing, Tran and Zhang
(arXiv:2304.09619, Conjecture 1.3). Membership in the set may depend
arbitrarily on the height of the rotated pole. We do not assume that the
allowed heights form an interval or are confined to one hemisphere.
-/

@[expose] public section

open MeasureTheory Pointwise Topology Filter Set Real Green78Compact Rotation

namespace Green78Caps
attribute [local instance] soTopologicalGroup soSecondCountable Rotation.soCompact Rotation.soConnected

lemma zz_right (a : SO3) (t : ℝ) : z (a * Z t) = z a := by
  change (a.val * (Z t).val) 2 2 = _
  simp [Matrix.mul_apply, Fin.sum_univ_three,Z,z]

lemma height_Y (t : ℝ) : z (Y t) = cos t := rfl

lemma height_prod (a b u : ℝ) :
    z (Y a * (Z u * Y b)) = cos a * cos b - cos u * (sin a * sin b) := by
  rw [zy,zz,height_Y]
  have hx : x (Z u * Y b) = cos u * sin b := by
    change ((Z u).val * (Y b).val) 0 2 = _
    simp [Matrix.mul_apply, Fin.sum_univ_three,Y,Z]
  rw [hx]
  ring

lemma Y_conj {s t : ℝ} (h : cos s = cos t) :
    ∃ p q, Y s = Z p * Y t * Z q := by
  have e : sin s ^ 2 = sin t ^ 2 := by
    have hs := sin_sq_add_cos_sq s
    rw [h] at hs
    linarith [sin_sq_add_cos_sq t]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with he|he
  · refine ⟨0,0,?_⟩
    rw [Z_zero,one_mul,mul_one]
    simp [Y,h,he]
  · refine ⟨π,π,Subtype.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z,Y,h,he]

lemma same_height {a b : SO3} (h : z a = z b) :
    ∃ p q, a = Z p * b * Z q := by
  obtain ⟨i,j,k,rfl⟩ := euler a
  obtain ⟨r,s,t,rfl⟩ := euler b
  simp only [zz_right,zz,height_Y] at h
  obtain ⟨u,v,he⟩ := Y_conj h
  refine ⟨i+u-r,v+k-t,?_⟩
  rw [he, ← mul_assoc (Z (i+u-r)), ← mul_assoc (Z (i+u-r)),
    ← Z_add, sub_add_cancel, mul_assoc _ (Z t), ← Z_add, add_sub_cancel,
    Z_add, Z_add]
  simp only [mul_assoc]

/-- Both outer rotations about the vertical axis preserve the set. -/
def Axial (A : Set SO3) : Prop :=
  ∀ ⦃a⦄, a ∈ A → ∀ p q : ℝ, Z p * a * Z q ∈ A

lemma Axial.close {A : Set SO3} (h : Axial A) {a b : SO3} (ha : a ∈ A)
    (hb : z b = z a) : b ∈ A := by
  obtain ⟨p,q,rfl⟩ := same_height hb
  exact h ha p q

lemma Axial.prod {A : Set SO3} (h : Axial A) : Axial (A*A) := by
  rintro _ ⟨a,ha,b,hb,rfl⟩ p q
  have hp : Z p * a ∈ A := by simpa [Z_zero] using h ha p 0
  have hq : b * Z q ∈ A := by simpa [Z_zero] using h hb 0 q
  simpa only [mul_assoc] using mul_mem_mul hp hq

noncomputable def radial (a : SO3) : ℝ := √(1 - z a ^ 2)

lemma radial_sq (a : SO3) : radial a ^ 2 = 1 - z a ^ 2 := by
  apply Real.sq_sqrt
  nlinarith [(z_mem a).1,(z_mem a).2]

lemma radial_pos (a : SO3) : 0 ≤ radial a := Real.sqrt_nonneg _

lemma height_range (a b : SO3) :
    -1 ≤ z a * z b - radial a * radial b ∧
    z a * z b + radial a * radial b ≤ 1 := by
  constructor
  · nlinarith [sq_nonneg (z a + z b), sq_nonneg (radial a - radial b),
      radial_sq a,radial_sq b]
  · nlinarith [sq_nonneg (z a - z b), sq_nonneg (radial a - radial b),
      radial_sq a,radial_sq b]

/-- Every height between the two extremal products occurs. -/
lemma Axial.band {A : Set SO3} (h : Axial A) {a b : SO3} (ha : a ∈ A) (hb : b ∈ A) :
    z ⁻¹' Icc (z a*z b - radial a*radial b) (z a*z b + radial a*radial b) ⊆ A*A := by
  intro c hc
  let s := arccos (z a)
  let t := arccos (z b)
  have he (u : ℝ) : z (Y s * (Z u * Y t)) = z a*z b - cos u * (radial a*radial b) := by
    rw [height_prod]
    simp only [s,t,cos_arccos (z_mem a).1 (z_mem a).2,cos_arccos (z_mem b).1 (z_mem b).2,
      sin_arccos,radial]
  have hf : Continuous fun u => z a*z b - cos u * (radial a*radial b) :=
    continuous_const.sub (continuous_cos.mul continuous_const)
  obtain ⟨u,hu⟩ := intermediate_value_univ 0 π hf (show z c ∈ Icc _ _ by
    simpa [sub_eq_add_neg] using (show z c ∈ Icc _ _ from hc))
  have h₁ : Y s ∈ A := h.close ha (cos_arccos (z_mem a).1 (z_mem a).2)
  have h₂ : Z u * Y t ∈ A := h.close hb (by
    rw [zz,height_Y]
    exact cos_arccos (z_mem b).1 (z_mem b).2)
  exact h.prod.close (mul_mem_mul h₁ h₂) ((he u).trans hu).symm

lemma Axial.cap {A : Set SO3} (h : Axial A) {a : SO3} (ha : a ∈ A) :
    z ⁻¹' Icc (2*z a ^ 2 - 1) 1 ⊆ A*A := by
  have he := h.band ha ha
  rwa [← sq, ← sq,radial_sq, show z a ^ 2 - (1-z a^2) = 2*z a^2-1 by ring,
    add_sub_cancel] at he

variable (μ : Measure SO3) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {A K : Set SO3}

lemma self_bound (h : Axial A) {a : SO3} (ha : a ∈ A) :
    1 - z a ^ 2 ≤ μ.real (A*A) := by
  have he := measureReal_mono (μ := μ) (h.cap ha)
  rw [slab μ (by nlinarith) le_rfl (by nlinarith [radial_sq a])] at he
  linarith

/-- Cross products add a disjoint southern band when both caps occur. -/
lemma cross_bound (h : Axial A) {a b : SO3} (ha : a ∈ A) (hb : b ∈ A)
    (hpos : 3/4 ≤ z a) (hneg : z b ≤ -(3/4)) :
    1 - z a ^ 2 + (1 - z b ^ 2) ≤ μ.real (A*A) := by
  let l := z a*z b - radial a*radial b
  let u := z a*z b + radial a*radial b
  have hu : u < 0 := by
    unfold u
    nlinarith [radial_sq a, radial_sq b, sq_nonneg (radial a - radial b),
      mul_nonneg (sub_nonneg.mpr hpos) (sub_nonneg.mpr hneg)]
  have hd (c : SO3) (hc : c ∈ A) (hcc : 9/16 ≤ z c ^ 2) :
      (1 - z c ^ 2) + radial a*radial b ≤ μ.real (A*A) := by
    have hdis : Disjoint (z ⁻¹' Icc (2*z c^2 - 1) 1) (z ⁻¹' Icc l u) := by
      refine disjoint_left.mpr fun d hd hd' => ?_
      change z d ∈ Icc _ _ at hd hd'
      linarith [hd.1,hd'.2]
    have hle := measureReal_mono (μ := μ) (union_subset (h.cap hc) (h.band ha hb))
    have hw : l ≤ u := sub_le_self _ (mul_nonneg (radial_pos a) (radial_pos b)) |>.trans
      (le_add_of_nonneg_right (mul_nonneg (radial_pos a) (radial_pos b)))
    rw [measureReal_union hdis (measurableSet_Icc.preimage cont_z.measurable),
      slab μ (by nlinarith) le_rfl (by nlinarith [radial_sq c]),
      slab μ (height_range a b).1 (height_range a b).2 hw] at hle
    linarith
  rcases le_total (radial a) (radial b) with hab|hab
  · nlinarith [hd b hb (by nlinarith),radial_sq a, mul_le_mul_of_nonneg_left hab (radial_pos a)]
  · nlinarith [hd a ha (by nlinarith),radial_sq b, mul_le_mul_of_nonneg_left hab (radial_pos b)]

lemma cap_bound {m c : ℝ} (hc : 0 ≤ c) (h : m ≤ (1-c)/2) :
    4*m*(1-m) ≤ 1 - c^2 := by
  nlinarith [mul_nonneg (show 0 ≤ 1-2*m-c by linarith) (show 0 ≤ 1-2*m+c by linarith)]

lemma compact_bound (h : Axial A) (hK : IsCompact K) (hKA : K ⊆ A)
    (hs : μ.real K ≤ 1/8) :
    4 * μ.real K * (1 - μ.real K) ≤ μ.real (A*A) := by
  by_cases mid : ∃ a ∈ K, -(3/4) < z a ∧ z a < 3/4
  · obtain ⟨a,ha,hl,hu⟩ := mid
    nlinarith [self_bound μ h (hKA ha), mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu)]
  let P := K ∩ {a | 3/4 ≤ z a}
  let N := K ∩ {a | z a ≤ -(3/4)}
  have hP : IsCompact P := hK.inter_right (isClosed_le continuous_const cont_z)
  have hN : IsCompact N := hK.inter_right (isClosed_le cont_z continuous_const)
  have he : K = P ∪ N := by
    ext a
    simp only [P,N,mem_inter_iff,mem_union,mem_ofPred_eq]
    constructor
    · intro ha
      by_cases hp : 3/4 ≤ z a
      · exact Or.inl ⟨ha,hp⟩
      · exact Or.inr ⟨ha,le_of_not_gt (fun hl => mid ⟨a,ha,hl,lt_of_not_ge hp⟩)⟩
    · rintro (⟨ha,_⟩|⟨ha,_⟩) <;> exact ha
  have hp : 0 ≤ μ.real P := measureReal_nonneg
  have hn : 0 ≤ μ.real N := measureReal_nonneg
  have heq : μ.real K = μ.real P + μ.real N := by
    rw [he]
    refine measureReal_union (disjoint_left.mpr fun a ha hb => ?_) hN.measurableSet
    exact (show -(3/4) < (3/4:ℝ) by norm_num).not_ge (le_trans ha.2 hb.2)
  have plus (hne : P.Nonempty) : ∃ a ∈ A, 3/4 ≤ z a ∧
      4*μ.real P*(1-μ.real P) ≤ 1 - z a ^ 2 := by
    obtain ⟨a,ha,hle⟩ := hP.exists_isMinOn hne cont_z.continuousOn
    have ha' : 3/4 ≤ z a := ha.2
    refine ⟨a,hKA ha.1, ha', cap_bound (by linarith) ?_⟩
    rw [← slab μ (by linarith : -1 ≤ z a) le_rfl (z_mem a).2]
    exact measureReal_mono fun b hb => ⟨hle hb,(z_mem b).2⟩
  have minus (hne : N.Nonempty) : ∃ b ∈ A, z b ≤ -(3/4) ∧
      4*μ.real N*(1-μ.real N) ≤ 1 - z b ^ 2 := by
    obtain ⟨b,hb,hle⟩ := hN.exists_isMaxOn hne cont_z.continuousOn
    have hb' : z b ≤ -(3/4) := hb.2
    refine ⟨b,hKA hb.1,hb',?_⟩
    rw [← neg_sq (z b)]
    apply cap_bound (by linarith)
    rw [show 1 - -z b = z b - -1 by ring,
      ← slab μ le_rfl (by linarith : z b ≤ 1) (z_mem b).1]
    exact measureReal_mono fun a ha => ⟨(z_mem a).1,hle ha⟩
  rcases P.eq_empty_or_nonempty with hpe|hpe
  · rw [hpe] at heq
    simp only [measureReal_empty,zero_add] at heq
    rw [heq]
    rcases N.eq_empty_or_nonempty with hne|hne
    · rw [hne,measureReal_empty,mul_zero,zero_mul]
      exact measureReal_nonneg
    obtain ⟨b,hb,_,hb'⟩ := minus hne
    exact hb'.trans (self_bound μ h hb)
  obtain ⟨a,ha,hap,ha'⟩ := plus hpe
  rcases N.eq_empty_or_nonempty with hne|hne
  · rw [hne,measureReal_empty,add_zero] at heq
    rw [heq]
    exact ha'.trans (self_bound μ h ha)
  obtain ⟨b,hb,hbn,hb'⟩ := minus hne
  rw [heq]
  nlinarith [cross_bound μ h ha hb hap hbn,mul_nonneg hp hn]

/-- The sharp quadratic lower bound for every small measurable union of double cosets. -/
theorem sharp (h : Axial A) (hm : MeasurableSet A) (hs : μ.real A ≤ 1/8) :
    4 * μ.real A * (1 - μ.real A) ≤ μ.real (A*A) := by
  by_contra! hn
  have hu : 0 < 4 * (1 - μ.real A) := by linarith
  have hl : 0 ≤ μ.real (A*A) / (4 * (1 - μ.real A)) :=
    div_nonneg measureReal_nonneg hu.le
  have hr : μ.real (A*A) / (4 * (1 - μ.real A)) < μ.real A :=
    (div_lt_iff₀ hu).mpr (by linarith)
  obtain ⟨K,hKA,hK,hk⟩ := hm.exists_lt_isCompact
    ((ENNReal.ofReal_lt_iff_lt_toReal hl (measure_ne_top μ A)).mpr hr)
  have hk' : μ.real (A*A) / (4 * (1 - μ.real A)) < μ.real K :=
    (ENNReal.ofReal_lt_iff_lt_toReal hl (measure_ne_top μ K)).mp hk
  have hle := measureReal_mono (μ := μ) hKA
  nlinarith [(div_lt_iff₀ hu).mp hk', compact_bound μ h hK hKA (hle.trans hs),
    mul_le_mul_of_nonneg_right hle (show 0 ≤ μ.real K from measureReal_nonneg)]

lemma haar : μ.IsHaarMeasure :=
  Measure.isHaarMeasure_of_isCompact_nonempty_interior μ univ isCompact_univ
    (by simp) (by simp) (by simp)

/-- Rotation of the coordinates takes the vertical axis to the axis given by g. -/
def AxialAt (g : SO3) (A : Set SO3) : Prop :=
  ∀ ⦃a⦄, a ∈ A → ∀ p q : ℝ, (g * Z p * g⁻¹) * a * (g * Z q * g⁻¹) ∈ A

theorem sharp_axial {g : SO3} (h : AxialAt g A) (hm : MeasurableSet A)
    (hs : μ.real A ≤ 1/8) : 4 * μ.real A * (1 - μ.real A) ≤ μ.real (A*A) := by
  have := haar μ
  let f := (MulAut.conj g).toMonoidHom
  have hc : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  have hpres : MeasurePreserving f μ μ :=
    MonoidHom.measurePreserving hc (MulAut.conj g).surjective rfl
  have he (S : Set SO3) : μ.real (f ⁻¹' S) = μ.real S := by
    apply congrArg ENNReal.toReal
    have hem : MeasurableEmbedding f := by
      exact (hc.isClosedEmbedding (MulAut.conj g).injective).measurableEmbedding
    exact (hem.map_apply μ S).symm.trans (congrArg (fun ν : Measure SO3 => ν S) hpres.map_eq)
  have hi : Axial (f ⁻¹' A) := by
    intro a ha p q
    rw [mem_preimage,map_mul,map_mul]
    exact h ha p q
  have hsub : (f ⁻¹' A) * (f ⁻¹' A) ⊆ f ⁻¹' (A*A) := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    rw [mem_preimage,map_mul]
    exact mul_mem_mul ha hb
  have hsharp := (sharp μ hi (hm.preimage hc.measurable) (by rwa [he])).trans
    (measureReal_mono hsub)
  rwa [he,he] at hsharp

/-- The same threshold works for every axis and all open unions of double cosets. -/
theorem green_axial :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set SO3, IsOpen A → μ.real A < δ →
      (∃ g, AxialAt g A) → (4 - ε) * μ.real A ≤ μ.real (A*A) := by
  intro ε hε
  refine ⟨min (1/8) (ε/4), by positivity, ?_⟩
  rintro A ha hs ⟨g,hg⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
  have hm : 0 ≤ μ.real A := measureReal_nonneg
  nlinarith [sharp_axial μ hg ha.measurableSet h₁.le, mul_le_mul_of_nonneg_right h₂.le hm]

/-- The north cap with a prescribed small mass is an open equality case. -/
theorem cap_equality {m : ℝ} (hm : 0 < m) (hs : m ≤ 1/8) :
    ∃ A : Set SO3, IsOpen A ∧ Axial A ∧ μ.real A = m ∧ μ.real (A*A) = 4*m*(1-m) := by
  let r := 1 - 2*m
  have hr : 3/4 ≤ r := by unfold r; linarith
  have hr' : r < 1 := by unfold r; linarith
  let A := {a | r < z a}
  have ha : IsOpen A := isOpen_lt continuous_const cont_z
  have hi : Axial A := by
    intro a h p q
    change r < z _
    rw [zz_right,zz]
    exact h
  have he : μ.real A = m := by
    have he' : A = z ⁻¹' Ioc r 1 := by
      ext a
      exact ⟨fun h => ⟨h,(z_mem a).2⟩,fun h => h.1⟩
    rw [he', measureReal_def, ← Measure.map_apply cont_z.measurable measurableSet_Ioc,
      height_law, smul_apply, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by linarith) le_rfl)),
      smul_eq_mul, ENNReal.toReal_mul]
    change _ * volume.real (Ioc r 1) = _
    rw [Real.volume_real_Ioc,max_eq_left (by linarith)]
    norm_num
    unfold r
    ring
  have hsub : A*A ⊆ z ⁻¹' Icc (2*r^2-1) 1 := by
    rintro _ ⟨a,ha',b,hb',rfl⟩
    refine ⟨?_,(z_mem _).2⟩
    change r < z a at ha'
    change r < z b at hb'
    obtain ⟨i,j,k,rfl⟩ := euler a
    obtain ⟨p,q,w,rfl⟩ := euler b
    simp only [zz_right,zz,height_Y] at ha' hb'
    dsimp only
    rw [← mul_assoc _ (Z p * Y q), zz_right, mul_assoc _ (Z k),
      ← mul_assoc (Z k), ← Z_add, mul_assoc (Z i), zz,height_prod]
    have h₁ : cos (k+p)*(sin j * sin q) ≤ (sin j ^ 2 + sin q ^ 2)/2 := by
      rcases le_total 0 (sin j * sin q) with hp|hp
      · nlinarith [mul_le_mul_of_nonneg_right (cos_le_one (k+p)) hp,sq_nonneg (sin j - sin q)]
      · nlinarith [mul_le_mul_of_nonpos_right (neg_one_le_cos (k+p)) hp,sq_nonneg (sin j + sin q)]
    have h₂ : 2*r^2 ≤ (cos j + cos q)^2/2 := by nlinarith
    nlinarith [sin_sq_add_cos_sq j,sin_sq_add_cos_sq q]
  refine ⟨A,ha,hi,he,le_antisymm ?_ ?_⟩
  · have hu := measureReal_mono (μ := μ) hsub
    rw [slab μ (by nlinarith) le_rfl (by nlinarith)] at hu
    unfold r at hu
    linarith
  · rw [← he]
    exact sharp μ hi ha.measurableSet (by rwa [he])

/-- At coefficient four the original quantifiers fail, even for north caps. -/
theorem no_four (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : Set SO3, IsOpen A ∧ Axial A ∧ 0 < μ.real A ∧ μ.real A < δ ∧
      μ.real (A*A) < 4 * μ.real A := by
  let m := min (δ/2) (1/8)
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨A,ha,hi,he,he'⟩ := cap_equality μ hm (min_le_right _ _)
  refine ⟨A,ha,hi,?_,?_,?_⟩
  · rwa [he]
  · rw [he]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · rw [he,he']
    nlinarith

end Green78Caps

module

public import Regroup

/-!
# Double counting translates along a compact connected subgroup

Machado, arXiv:2401.14062, Section 4.4. Only the equal-measure argument
is needed, in its minimum form for unequal slices. Instead of projecting
onto a nearest point in the subgroup we use Kemperman's inequality to
bound the multiplicities of the product slices.
-/

@[expose] public section

open MeasureTheory Pointwise Set Filter Topology Green78Compact

namespace Green78Cover

variable {G H : Type*}
  [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [Group H] [IsTopologicalGroup H] [CompactSpace H]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  (ν : Measure H) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {φ : H →* G} {X Y V W : Set G} {C : Set H}

lemma continuous_slice (hV : IsCompact V) (X : Set G) :
    Continuous (fun x : G => μ.real (X ∩ x • V)) := by
  have step (x y : G) :
      μ.real (X ∩ x • V) ≤ μ.real (X ∩ y • V) + loss μ V (x⁻¹*y) := by
    have hsub : X ∩ x • V ⊆ X ∩ y • V ∪ (x • V \ (x • V ∩ y • V)) := by
      rintro z ⟨hx,hz⟩
      by_cases h : z ∈ y • V
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hz,fun k => h k.2⟩
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    have he : x • V ∩ y • V = x • (V ∩ (x⁻¹*y) • V) := by
      rw [smul_set_inter,smul_smul,mul_inv_cancel_left]
    rw [measureReal_sdiff inter_subset_left ((hV.smul x).inter (hV.smul y)).measurableSet,
      he,real_smul,real_smul]
    exact le_rfl
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have ht : Tendsto (fun y => loss μ V (x⁻¹*y)) (𝓝 x) (𝓝 0) := by
    simpa [loss_one,Function.comp_def] using ((continuous_loss μ hV).comp (continuous_const.mul continuous_id :
      Continuous fun y => x⁻¹*y)).tendsto x
  have lu := (tendsto_const_nhds (x := μ.real (X ∩ x • V))).sub ht
  have hu := (tendsto_const_nhds (x := μ.real (X ∩ x • V))).add ht
  rw [sub_zero] at lu
  rw [add_zero] at hu
  refine lu.squeeze hu (fun y => ?_) (fun y => step y x |>.trans ?_)
  · exact sub_le_iff_le_add.mpr (step x y)
  · rw [← loss_inv μ V (y⁻¹*x),mul_inv_rev,inv_inv]

def centers (φ : H →* G) (V : Set G) (x : G) := {h | x ∈ φ h • V}

omit [μ.IsMulLeftInvariant] [ν.IsMulLeftInvariant] [CompactSpace H] [T2Space H] [IsTopologicalGroup H] in
lemma slice_integral (hc : Continuous φ) (hX : IsCompact X) (hV : IsCompact V) :
    ∫⁻ h, μ (X ∩ φ h • V) ∂ν =
      ∫⁻ x, X.indicator (fun z => ν (centers φ V z)) x ∂μ := by
  let E : Set (H × G) := {p | p.2 ∈ X ∧ (φ p.1)⁻¹ * p.2 ∈ V}
  have he : MeasurableSet E := (hX.measurableSet.preimage measurable_snd).inter
    (hV.measurableSet.preimage ((hc.measurable.comp measurable_fst).inv.mul measurable_snd))
  have h₁ (h : H) : Prod.mk h ⁻¹' E = X ∩ φ h • V := by
    ext; simp [E,mem_smul_set_iff_inv_smul_mem]
  have h₂ (x : G) : ν ((fun h => (h,x)) ⁻¹' E) =
      X.indicator (fun z => ν (centers φ V z)) x := by
    by_cases hx : x ∈ X
    · rw [indicator_of_mem hx]
      congr 1
      ext; simp [E,hx,centers,mem_smul_set_iff_inv_smul_mem]
    · simp [hx,E]
  have h := (Measure.prod_apply (μ := ν) (ν := μ) he).symm.trans (Measure.prod_apply_symm he)
  simp_rw [h₁,h₂] at h
  exact h

omit [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [IsTopologicalGroup G] [T2Space H] [SecondCountableTopology H]
    [CompactSpace H] [IsProbabilityMeasure ν] in
lemma lower_centers (h : (φ '' C)⁻¹ * W ⊆ V) {x : G} (hx : x ∈ range φ * W) :
    ν C ≤ ν (centers φ V x) := by
  obtain ⟨_,⟨u,rfl⟩,w,hw,rfl⟩ := mem_mul.mp hx
  rw [← measure_smul (μ := ν) u C]
  apply measure_mono
  intro y hy
  obtain ⟨b,hb,rfl⟩ := mem_smul_set.mp hy
  apply mem_smul_set_iff_inv_smul_mem.mpr
  rw [smul_eq_mul,smul_eq_mul,map_mul,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  exact h (mul_mem_mul (inv_mem_inv.mpr (mem_image_of_mem φ hb)) hw)

variable [ConnectedSpace H]

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
lemma upper_centers (hc : Continuous φ) (hV : IsCompact V) (x : G)
    {b : ℝ} (hb : ν.real (φ ⁻¹' (V * V⁻¹)) ≤ b) (hs : b ≤ 1/2) :
    2 * ν.real (centers φ V x) ≤ b := by
  let T := centers φ V x
  have ht : IsCompact T := by
    have he : T = (fun u => (φ u)⁻¹ * x) ⁻¹' V := by
      ext; simp [T,centers,mem_smul_set_iff_inv_smul_mem]
    rw [he]
    exact (hV.isClosed.preimage (hc.inv.mul continuous_const)).isCompact
  have hsub : T⁻¹ * T ⊆ φ ⁻¹' (V * V⁻¹) := by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hz
    have ha := mem_smul_set_iff_inv_smul_mem.mp (show x ∈ φ u⁻¹ • V from mem_inv.mp hu)
    have hb' := mem_smul_set_iff_inv_smul_mem.mp (show x ∈ φ v • V from hv)
    rw [smul_eq_mul,map_inv,inv_inv] at ha
    rw [smul_eq_mul] at hb'
    rw [mem_preimage,map_mul]
    exact mem_mul.mpr ⟨_,ha,_,inv_mem_inv.mpr hb',by simp [mul_assoc]⟩
  have hu := (measureReal_mono hsub).trans hb
  by_cases hp : 0 < ν.real T
  · have he := (kemperman_inv ν ht ht hp hp (hu.trans hs)).trans hu
    rwa [two_mul]
  · change 2 * ν.real T ≤ _
    linarith [measureReal_nonneg (μ := ν) (s := T⁻¹*T)]

omit [μ.IsMulLeftInvariant] in
/-- Summing the slice inequality costs at most b / (2 ν(C)). -/
lemma sum_slices (hc : Continuous φ) (hX : IsCompact X) (hY : IsCompact Y)
    (hV : IsCompact V) (hW : (φ '' C)⁻¹ * W ⊆ V) (hx : X ⊆ range φ * W)
    {b c : ℝ} (hb : ν.real (φ ⁻¹' ((V*V⁻¹)*(V*V⁻¹)⁻¹)) ≤ b) (hs : b ≤ 1/2)
    (hp : 0 ≤ c) (hl : ∀ u : H, c * μ.real (X ∩ φ u • V) ≤ μ.real (Y ∩ φ u • (V*V⁻¹))) :
    c * ν.real C * μ.real X ≤ (b/2) * μ.real Y := by
  have hb' := (measureReal_nonneg.trans hb)
  have hu : ∫⁻ u, ENNReal.ofReal c * μ (X ∩ φ u • V) ∂ν ≤
      ∫⁻ u, μ (Y ∩ φ u • (V*V⁻¹)) ∂ν := by
    apply lintegral_mono
    intro u
    dsimp only
    have he := ENNReal.ofReal_le_ofReal (hl u)
    rwa [ENNReal.ofReal_mul hp,measureReal_def,measureReal_def,ENNReal.ofReal_toReal
      (measure_ne_top μ _),ENNReal.ofReal_toReal (measure_ne_top μ _)] at he
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,slice_integral μ ν hc hX hV,
    slice_integral μ ν hc hY (hV.mul hV.inv)] at hu
  have hlo : ∫⁻ x, X.indicator (fun _ => ν C) x ∂μ ≤
      ∫⁻ x, X.indicator (fun z => ν (centers φ V z)) x ∂μ := by
    apply lintegral_mono
    intro x
    by_cases h : x ∈ X
    · simpa only [indicator_of_mem h] using lower_centers ν hW (hx h)
    · simp [h]
  have hhi : ∫⁻ x, Y.indicator (fun z => ν (centers φ (V*V⁻¹) z)) x ∂μ ≤
      ∫⁻ x, Y.indicator (fun _ => ENNReal.ofReal (b/2)) x ∂μ := by
    apply lintegral_mono
    intro x
    by_cases h : x ∈ Y
    · simp only [indicator_of_mem h]
      have he : ν.real (centers φ (V*V⁻¹) x) ≤ b/2 := by
        linarith [upper_centers ν hc (hV.mul hV.inv) x hb hs]
      have hi := ENNReal.ofReal_le_ofReal he
      rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)] at hi
    · simp [h]
  have he := (mul_le_mul_of_nonneg_left hlo (show 0 ≤ ENNReal.ofReal c from zero_le)).trans (hu.trans hhi)
  rw [lintegral_indicator hX.measurableSet,lintegral_indicator hY.measurableSet,
    setLIntegral_const,setLIntegral_const] at he
  have hf := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ b/2)] at hf
  rw [mul_assoc]
  exact hf

variable {μ}

lemma LocalBound.slices (hc : Continuous φ) (hX : IsCompact X) (hY : IsCompact Y)
    (hV : IsCompact V) (hW : (φ '' C)⁻¹ * W ⊆ V) (hx : X ⊆ range φ * W)
    {b c : ℝ} (hb : ν.real (φ ⁻¹' ((V*V⁻¹)*(V*V⁻¹)⁻¹)) ≤ b) (hs : b ≤ 1/2)
    (hp : 0 ≤ c) (hl : LocalBound μ V c) (v : H)
    (hm : ∀ u : H, μ.real (X ∩ φ u • V) ≤ μ.real (Y ∩ φ v • V)) :
    c * ν.real C * μ.real X ≤ (b/2) * μ.real (X*Y⁻¹) := by
  let P := (X*Y⁻¹)*{φ v}
  have hP : IsCompact P := (hX.mul hY.inv).mul isCompact_singleton
  have he : μ.real P = μ.real (X*Y⁻¹) := by
    rw [← real_inv μ hP]
    unfold P
    rw [mul_inv_rev,inv_singleton,singleton_mul]
    change μ.real ((φ v)⁻¹ • (X * Y⁻¹)⁻¹) = _
    rw [real_smul,real_inv μ (hX.mul hY.inv)]
  rw [← he]
  apply sum_slices μ ν hc hX hP hV hW hx hb hs hp
  intro u
  have hu := hl.translate (hX.inter (hV.smul (φ u))) (hY.inter (hV.smul (φ v)))
    inter_subset_right inter_subset_right
  rw [min_eq_left (hm u)] at hu
  let T := (X ∩ φ u • V) * (Y ∩ φ v • V)⁻¹
  have hT : IsCompact T := (hX.inter (hV.smul _)).mul (hY.inter (hV.smul _)).inv
  have he' : μ.real (T*{φ v}) = μ.real T := by
    rw [← real_inv μ (hT.mul isCompact_singleton),mul_inv_rev,inv_singleton,singleton_mul]
    change μ.real ((φ v)⁻¹ • T⁻¹) = _
    rw [real_smul,real_inv μ hT]
  refine hu.trans (he'.ge.trans (measureReal_mono ?_))
  refine subset_inter (mul_subset_mul_right (mul_subset_mul inter_subset_left
    (inv_subset_inv.mpr inter_subset_left))) ?_
  intro z hz
  obtain ⟨_,⟨a,ha,d,hd,rfl⟩,_,rfl,rfl⟩ := mem_mul.mp hz
  have ha' := mem_smul_set_iff_inv_smul_mem.mp ha.2
  have hd' := mem_smul_set_iff_inv_smul_mem.mp (mem_inv.mp hd).2
  apply mem_smul_set_iff_inv_smul_mem.mpr
  exact mem_mul.mpr ⟨_,ha',_,inv_mem_inv.mpr hd',by simp [mul_assoc]⟩

/-- Transfer a local product estimate from a window to the entire tube. -/
theorem LocalBound.tube (hc : Continuous φ)
    (hV : IsCompact V) (hW : (φ '' C)⁻¹ * W ⊆ V)
    {b c d : ℝ} (hb : ν.real (φ ⁻¹' ((V*V⁻¹)*(V*V⁻¹)⁻¹)) ≤ b) (hs : b ≤ 1/2)
    (hp : 0 ≤ c) (hl : LocalBound μ V c) (hb' : 0 < b)
    (hd : (b/2)*d ≤ c * ν.real C) : LocalBound μ (range φ * W) d := by
  intro X Y hX hY hx hy
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (((continuous_slice μ hV X).comp hc).continuousOn)
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (((continuous_slice μ hV Y).comp hc).continuousOn)
  apply le_of_mul_le_mul_left _ (show 0 < b/2 by positivity)
  rw [← mul_assoc]
  have hp' : 0 ≤ c * ν.real C := mul_nonneg hp measureReal_nonneg
  have hn : 0 ≤ min (μ.real X) (μ.real Y) := le_min measureReal_nonneg measureReal_nonneg
  rcases le_total (μ.real (X ∩ φ u • V)) (μ.real (Y ∩ φ v • V)) with h|h
  · exact (mul_le_mul hd (min_le_left _ _) hn hp').trans
      (hl.slices ν hc hX hY hV hW hx hb hs hp v (fun w => (hu (mem_univ w)).trans h))
  · have he := hl.slices ν hc hY hX hV hW hy hb hs hp u (fun w => (hv (mem_univ w)).trans h)
    rw [← real_inv μ (hY.mul hX.inv),mul_inv_rev,inv_inv] at he
    exact (mul_le_mul hd (min_le_right _ _) hn hp').trans he

end Green78Cover

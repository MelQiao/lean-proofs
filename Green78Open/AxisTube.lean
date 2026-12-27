module

public import Slices
public import Subgroups

/-!
# From local multiplication to neighbourhoods of circle subgroups

We thicken a small symmetric arc in a circle subgroup while controlling the
measure of its fourth power in the circle. Together with Slices this recovers
the loss of exactly one dimension, up to an arbitrarily small error, in the
equal-measure version of Machado's near-subgroup inequality.
-/

@[expose] public section

open MeasureTheory Pointwise Set Filter Topology Green78Compact

namespace Green78Cover

variable {G H : Type*} [TopologicalSpace G] [T2Space G] [Group G]
  [IsTopologicalGroup G] [CompactSpace G] {K U : Set G}

omit [T2Space G] [CompactSpace G] in
lemma neighborhood_pow (hK : IsCompact K) (ho : IsOpen U) (n : ℕ)
    (h : K^n ⊆ U) : ∃ V : Set G, IsOpen V ∧ K ⊆ V ∧ V^n ⊆ U := by
  induction n generalizing U with
  | zero => exact ⟨univ,isOpen_univ,subset_univ _,by simpa using h⟩
  | succ n ih =>
    have he : (K^n) ×ˢ K ⊆ (fun p : G × G => p.1*p.2) ⁻¹' U := by
      rw [pow_succ] at h
      exact fun _ hx => h (mul_mem_mul hx.1 hx.2)
    obtain ⟨P,Q,hp,hq,hk,hl,hs⟩ := generalized_tube_lemma (pow_compact hK n) hK
      (ho.preimage continuous_mul) he
    obtain ⟨V,hV,hkv,hv⟩ := ih hp hk
    refine ⟨V ∩ Q,hV.inter hq,subset_inter hkv hl,?_⟩
    rw [pow_succ]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact hs (show (x,y) ∈ P ×ˢ Q from ⟨hv (pow_subset_pow_left inter_subset_left hx),hy.2⟩)

lemma symmetric_window (hK : IsCompact K) (hi : K⁻¹ = K) (ho : IsOpen U) (n : ℕ)
    (h : K^n ⊆ U) :
    ∃ V : Set G, IsCompact V ∧ V⁻¹ = V ∧ K ⊆ interior V ∧ V^n ⊆ U := by
  obtain ⟨P,hp,hk,hp'⟩ := neighborhood_pow hK ho n h
  obtain ⟨Q,hq,hqk,hqp⟩ := normal_exists_closure_subset hK.isClosed hp hk
  refine ⟨closure Q ∩ (closure Q)⁻¹,isClosed_closure.isCompact.inter isClosed_closure.isCompact.inv,
    by rw [inter_inv,inv_inv,inter_comm],?_,(pow_subset_pow_left
      (inter_subset_left.trans hqp)).trans hp'⟩
  have hh : K ⊆ Q⁻¹ := by simpa [hi] using inv_subset_inv.mpr hqk
  exact (subset_inter hqk hh).trans (interior_maximal
    (inter_subset_inter subset_closure (inv_subset_inv.mpr subset_closure)) (hq.inter hq.inv))

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [TopologicalSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [Group H] [IsTopologicalGroup H] [CompactSpace H]
    [ConnectedSpace H] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (ν : Measure H) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    {φ : H →* G} {C : Set H} {c d : ℝ}

/-- The cost in the product estimate is half the fourth-power expansion
ratio of a compact subset of the subgroup, up to arbitrarily small error. -/
theorem LocalBound.enlarge (hc : Continuous φ) (hin : Function.Injective φ)
    (hp : 0 ≤ c) (hl : LocalBound μ U c) (ho : IsOpen U)
    (hC : IsCompact C) (hi : C⁻¹ = C) (hsub : φ '' C ⊆ U)
    {b : ℝ} (hb : ν.real (C^4) < b) (hs : b ≤ 1/2)
    (hd : b/2*d ≤ c * ν.real C) :
    ∃ T : Set G, IsOpen T ∧ range φ ⊆ T ∧ LocalBound μ T d := by
  obtain ⟨O,hO,ho',hm⟩ := (pow_compact hC 4).exists_isOpen_lt_of_lt (μ := ν) (ENNReal.ofReal b)
    ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top ν _)).mpr hb)
  let P := (φ '' Oᶜ)ᶜ
  have hP : IsOpen P := (ho'.isClosed_compl.isCompact.image hc).isClosed.isOpen_compl
  have hsub' : (φ '' C)^4 ⊆ P := by
    rw [← image_pow]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact hy ((hin he).symm ▸ hO hx)
  have hi' : (φ '' C)⁻¹ = φ '' C := by rw [← image_inv,hi]
  obtain ⟨V,hV,hvi,hv,hvp⟩ := symmetric_window (hC.image hc) hi' hP 4 hsub'
  obtain ⟨B,hB,hbi,hb',hbu⟩ := symmetric_window (hC.image hc) hi' ho 1 (by rwa [pow_one])
  rw [pow_one] at hbu
  let D := V ∩ B
  have hdi : D⁻¹ = D := by unfold D; rw [inter_inv,hvi,hbi]
  have hD : IsCompact D := hV.inter hB
  have hD' : φ '' C ⊆ interior D := by rw [show D = V ∩ B from rfl,interior_inter]; exact subset_inter hv hb'
  obtain ⟨W,hw,hw'⟩ := compact_open_separated_mul_right (hC.image hc) isOpen_interior hD'
  obtain ⟨R,hr,hro,h1⟩ := mem_nhds_iff.mp hw
  have hR : (φ '' C)⁻¹ * R ⊆ D := by
    rw [hi']
    exact (mul_subset_mul_left hr).trans (hw'.trans interior_subset)
  have hd' : ν.real (φ ⁻¹' ((D*D⁻¹)*(D*D⁻¹)⁻¹)) ≤ b := by
    have hek : (D*D⁻¹)*(D*D⁻¹)⁻¹ = D^4 := by
      rw [hdi,mul_inv_rev,hdi,← sq,← sq,← pow_mul]
    rw [hek]
    have hdp := (pow_subset_pow_left (show D ⊆ V from inter_subset_left)).trans hvp
    have hdo : φ ⁻¹' (D^4) ⊆ O := by
      intro x hx
      by_contra hx'
      exact hdp hx (mem_image_of_mem φ hx')
    exact (measureReal_mono hdo).trans
      ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top ν _)).mp hm).le
  have hld : LocalBound μ D c := fun X Y x y a b =>
    hl X Y x y (a.trans (inter_subset_right.trans hbu)) (b.trans (inter_subset_right.trans hbu))
  refine ⟨range φ * R,IsOpen.mul_left hro,?_,hld.tube ν hc hD hR hd' hs hp
    (measureReal_nonneg.trans_lt hb) hd⟩
  exact fun x hx => ⟨x,hx,1,h1,mul_one _⟩

omit [SecondCountableTopology H] in
/-- Positive arcs with fourth power covered by four translates of the arc. -/
lemma small_arc [Nontrivial H] (p : ℝ → H) (hp : Continuous p)
    (hs : Function.Surjective p) (hz : p 0 = 1)
    (ha : ∀ x y, p (x+y) = p x * p y) {O : Set H} (ho : IsOpen O) (h1 : 1 ∈ O) :
    ∃ C : Set H, IsCompact C ∧ C⁻¹ = C ∧ C ⊆ O ∧ 0 < ν.real C ∧ ν.real C < 1/16 ∧
      ν.real (C^4) ≤ 4 * ν.real C := by
  have := Measure.isHaarMeasure_of_isCompact_nonempty_interior ν univ isCompact_univ
    (by simp) (by simp) (by simp)
  obtain ⟨T,ht,hT,hm⟩ := (isCompact_singleton (x := (1:H))).exists_isOpen_lt_of_lt
    (μ := ν) (ENNReal.ofReal (1/16)) (by rw [measure_singleton]; positivity)
  have hn : p ⁻¹' (O ∩ T) ∈ 𝓝 (0:ℝ) := ((ho.inter hT).preimage hp).mem_nhds
    (by rw [mem_preimage,hz]; exact ⟨h1,ht rfl⟩)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hn
  let t := r/2
  have hpos : 0 < t := by unfold t; positivity
  let I := fun u : ℝ => p '' Icc (-u) u
  have hi : I t ⊆ O ∩ T := by
    rintro _ ⟨x,hx,rfl⟩
    apply hsub
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    unfold t at hx
    constructor <;> linarith [hx.1,hx.2]
  have hcov : (⋃ n : ℤ, p (n*t) • I t) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro y
    obtain ⟨x,rfl⟩ := hs y
    let n := ⌊x/t⌋
    have hle : (n:ℝ)*t ≤ x := (le_div_iff₀ hpos).mp (Int.floor_le _)
    have hgt : x < ((n:ℝ)+1)*t := (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one _)
    refine ⟨n,mem_smul_set.mpr ⟨_,mem_image_of_mem p
      (show x-n*t ∈ Icc (-t) t from ⟨by linarith,by linarith⟩),?_⟩⟩
    rw [smul_eq_mul,← ha,add_sub_cancel]
  have hp' : 0 < ν.real (I t) := by
    refine lt_of_le_of_ne measureReal_nonneg ?_
    intro he
    have hh := (measureReal_eq_zero_iff (measure_ne_top ν _)).mp he.symm
    have hu : ν (⋃ n : ℤ, p (n*t) • I t) = 0 :=
      measure_iUnion_null fun n => by rw [measure_smul,hh]
    rw [hcov,measure_univ] at hu
    exact one_ne_zero hu
  have step (u : ℝ) (hu : 0 < u) :
      I u ^ 2 ⊆ I (2*u) ∧ ν.real (I (2*u)) ≤ 2 * ν.real (I u) := by
    constructor
    · rw [sq]
      rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨x+y,⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩,ha _ _⟩
    have hh : I (2*u) ⊆ p (-u) • I u ∪ p u • I u := by
      rintro _ ⟨x,hx,rfl⟩
      rcases le_total x 0 with h|h
      · exact Or.inl (mem_smul_set.mpr ⟨_,mem_image_of_mem p (show x+u ∈ Icc (-u) u from
          ⟨by linarith [hx.1],by linarith⟩),by rw [smul_eq_mul,← ha]; ring_nf⟩)
      · exact Or.inr (mem_smul_set.mpr ⟨_,mem_image_of_mem p (show x-u ∈ Icc (-u) u from
          ⟨by linarith,by linarith [hx.2]⟩),by rw [smul_eq_mul,← ha,add_sub_cancel]⟩)
    refine (measureReal_mono hh).trans ((measureReal_union_le _ _).trans ?_)
    rw [real_smul,real_smul,two_mul]
  refine ⟨I t,isCompact_Icc.image hp,?_,hi.trans inter_subset_left,hp',?_,?_⟩
  · have hneg (x : ℝ) : (p x)⁻¹ = p (-x) := by
      rw [inv_eq_iff_mul_eq_one,← ha,add_neg_cancel,hz]
    have hin : (I t)⁻¹ ⊆ I t := by
      intro y hy
      obtain ⟨x,hx,he⟩ := mem_inv.mp hy
      refine ⟨-x,⟨by linarith [hx.2],by linarith [hx.1]⟩,?_⟩
      rw [← hneg,he,inv_inv]
    exact Subset.antisymm hin (by simpa using inv_subset_inv.mpr hin)
  · exact (measureReal_mono (hi.trans inter_subset_right)).trans_lt
      ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top ν _)).mp hm)
  · have h₂ := step t hpos
    have h₄ := step (2*t) (by positivity)
    have hh := measureReal_mono (μ := ν) ((pow_subset_pow_left h₂.1).trans h₄.1)
    rw [← pow_mul] at hh
    linarith [h₂.2,h₄.2]

open Rotation Green78Caps

attribute [local instance] soTopologicalGroup soSecondCountable Rotation.soCompact

/-- The standard circle of rotations. -/
noncomputable def pole : Subgroup SO3 where
  carrier := range Z
  one_mem' := ⟨0,Z_zero⟩
  mul_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨x+y,Z_add _ _⟩
  inv_mem' := by
    rintro _ ⟨x,rfl⟩
    exact ⟨-x,by rw [eq_inv_iff_mul_eq_one,← Z_add,neg_add_cancel,Z_zero]⟩

theorem pole_closed : IsClosed (pole : Set SO3) := by
  have he : (pole : Set SO3) = {a | z a = 1} := by
    ext a
    constructor
    · rintro ⟨x,rfl⟩; rfl
    · intro ha
      obtain ⟨x,hx⟩ := height_one ha
      exact ⟨x,hx.symm⟩
  rw [he]
  exact isClosed_eq cont_z continuous_const

theorem pole_tube (μ : Measure SO3) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ε : ℝ} (he : 0 < ε) (he' : ε < 3) {U : Set SO3} (ho : IsOpen U) (h1 : 1 ∈ U)
    (hl : LocalBound μ U (8-ε)) :
    ∃ T : Set SO3, IsOpen T ∧ (pole : Set SO3) ⊆ T ∧ LocalBound μ T (4-ε) := by
  let : CompactSpace pole := isCompact_iff_compactSpace.mp pole_closed.isCompact
  let : PreconnectedSpace pole := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_range Z_cont)
  let : ConnectedSpace pole := ⟨inferInstance⟩
  let : SecondCountableTopology pole := TopologicalSpace.secondCountableTopology_induced pole SO3 Subtype.val
  let p : ℝ → pole := fun x => ⟨Z x,⟨x,rfl⟩⟩
  have hp : Continuous p := Z_cont.subtype_mk _
  have ha (x y : ℝ) : p (x+y) = p x * p y := Subtype.ext (Z_add _ _)
  have hs : Function.Surjective p := by
    rintro ⟨_,t,rfl⟩
    exact ⟨t,rfl⟩
  have hz : p 0 = 1 := Subtype.ext Z_zero
  let : Nontrivial pole := by
    refine ⟨p Real.pi,1,fun h => ?_⟩
    have he := congrArg (fun a : pole => a.val.val 0 0) h
    change Real.cos Real.pi = 1 at he
    rw [Real.cos_pi] at he
    norm_num at he
  let K : TopologicalSpace.PositiveCompacts pole := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let η := Measure.haarMeasure K
  let : IsProbabilityMeasure η := ⟨Measure.haarMeasure_self (K₀ := K)⟩
  have hc : Continuous pole.subtype := continuous_subtype_val
  obtain ⟨C,hC,hi,hu,hp',hm,h₄⟩ := small_arc η p hp hs hz ha
    (ho.preimage hc) (by simpa using h1)
  let b := (4+ε/2)*η.real C
  have hb : η.real (C^4) < b := h₄.trans_lt (by unfold b; nlinarith)
  have hble : b ≤ 1/2 := by unfold b; nlinarith
  have hd : b/2*(4-ε) ≤ (8-ε)*η.real C := by
    unfold b
    nlinarith [mul_nonneg (sq_nonneg ε) hp'.le]
  obtain ⟨T,hT,ht,hl'⟩ := hl.enlarge η hc pole.subtype_injective (by linarith)
    ho hC hi (image_subset_iff.mpr hu) hb hble hd
  exact ⟨T,hT,fun a ha => ht ⟨⟨a,ha⟩,rfl⟩,hl'⟩

end Green78Cover

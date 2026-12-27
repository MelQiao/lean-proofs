module

public import Approximate

/-!
# From an approximate subgroup cover to one pair of concentrated sets

Adapted from Machado, arXiv:2401.14062, Lemma 4.7 and Section 4.5.
Only the equal-measure case is needed. The two inputs to the local product
estimate need not have equal measure. We keep the original doubling ratio
by choosing the larger of two maximal pieces and summing against it.
-/

@[expose] public section

open MeasureTheory Pointwise Set Green78Compact

namespace Green78Cover

variable {G : Type*} [Group G] {S A B : Set G}

/-- Merge intersecting windows, retaining disjointness after doubling their size. -/
lemma regroup {S : Set G} (N : ℕ) (h1 : 1 ∈ S) (hi : S⁻¹ = S)
    (F : Finset G) (hc : F.card ≤ N) (hf : A ⊆ (F : Set G) * S) :
    ∃ (T : Set G) (D : Finset G), 1 ∈ T ∧ T⁻¹ = T ∧ T ⊆ S^(5^N) ∧
      A ⊆ (D : Set G) * T ∧ (D : Set G).PairwiseDisjoint (fun d => d • (T^2)) ∧
      ∃ n : ℕ, T = S^n := by
  classical
  by_cases hd : (F : Set G).PairwiseDisjoint (fun d => d • (S^2))
  · refine ⟨S,F,h1,hi,?_,hf,hd,1,(pow_one _).symm⟩
    simpa only [pow_one] using pow_subset_pow_right h1 (show 1 ≤ 5^N from Nat.one_le_pow N 5 (by norm_num))
  rw [pairwiseDisjoint_iff] at hd
  push Not at hd
  obtain ⟨i,hiF,j,hjF,⟨z,hzi,hzj⟩,hne⟩ := hd
  obtain ⟨u,hu,hu'⟩ := mem_smul_set.mp hzi
  obtain ⟨v,hv,hv'⟩ := mem_smul_set.mp hzj
  have hji : j ∈ F.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne,hjF⟩
  have hsub : A ⊆ (↑(F.erase i) : Set G) * S^5 := by
    intro a ha
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp (hf ha)
    by_cases h : x = i
    · subst x
      have huv : v*u⁻¹ ∈ S^4 := by
        have hu₁ := inv_mem_inv.mpr hu
        rw [← inv_pow,hi] at hu₁
        simpa only [← pow_add] using mul_mem_mul hv hu₁
      have he : j*v = i*u := hv'.trans hu'.symm
      rw [pow_succ]
      refine mem_mul.mpr ⟨j,hji,_,mul_mem_mul huv hy,?_⟩
      rw [← mul_assoc,← mul_assoc,he,mul_inv_cancel_right]
    · have hs : S ⊆ S^5 := by
        simpa only [pow_one] using pow_subset_pow_right h1 (show 1 ≤ 5 by norm_num)
      exact mul_mem_mul (show x ∈ (↑(F.erase i) : Set G) from
        Finset.mem_erase.mpr ⟨h,hx⟩) (hs hy)
  have hp : 0 < F.card := Finset.card_pos.mpr ⟨i,hiF⟩
  have hle : (F.erase i).card ≤ N - 1 := by rw [Finset.card_erase_of_mem hiF]; omega
  obtain ⟨T,D,hT,ht,hs,ha,hd,n,he⟩ := regroup (S := S^5) (N-1) (one_mem_pow h1)
    (by rw [← inv_pow,hi]) _ hle hsub
  refine ⟨T,D,hT,ht,?_,ha,hd,5*n,by rw [he,pow_mul]⟩
  rw [← pow_mul,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ N)] at hs
  exact hs
termination_by N
decreasing_by omega

variable [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [IsTopologicalGroup G]
  {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- A local lower bound on all pairs, in the weaker minimum form. -/
def LocalBound (μ : Measure G) (U : Set G) (c : ℝ) : Prop :=
  ∀ X Y : Set G, IsCompact X → IsCompact Y → X ⊆ U → Y ⊆ U →
    c * min (μ.real X) (μ.real Y) ≤ μ.real (X * Y⁻¹)

variable {U X Y : Set G} {c : ℝ}

lemma LocalBound.translate (hl : LocalBound μ U c)
    (hX : IsCompact X) (hY : IsCompact Y) {x y : G}
    (hx : X ⊆ x • U) (hy : Y ⊆ y • U) :
    c * min (μ.real X) (μ.real Y) ≤ μ.real (X * Y⁻¹) := by
  have h := hl (x⁻¹ • X) (y⁻¹ • Y) (hX.smul _) (hY.smul _)
    (by simpa using smul_set_mono (a := x⁻¹) hx)
    (by simpa using smul_set_mono (a := y⁻¹) hy)
  rw [real_smul,real_smul,translate_mul,real_smul,
    ← real_inv μ (hX.mul (hY.smul _).inv),mul_inv_rev,inv_inv,translate_mul,real_smul,
    ← real_inv μ (hY.mul hX.inv),mul_inv_rev,inv_inv] at h
  exact h

omit [SecondCountableTopology G] [μ.IsMulLeftInvariant] in
lemma sum_pieces (hA : IsCompact A) (hS : IsCompact S) (D : Finset G)
    (ha : A ⊆ (D : Set G)*S) (hd : (D : Set G).PairwiseDisjoint (fun d => d • S)) :
    μ.real A = ∑ d ∈ D, μ.real (A ∩ d • S) := by
  have he : A = ⋃ d ∈ D, A ∩ d • S := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun _ _ => inter_subset_left)
    intro a h
    obtain ⟨d,hd,s,hs,he⟩ := mem_mul.mp (ha h)
    exact mem_iUnion₂.mpr ⟨d,hd,h,mem_smul_set.mpr ⟨s,hs,he⟩⟩
  conv_lhs => rw [he]
  apply measureReal_biUnion_finset
  · exact fun i hi j hj hn => (hd hi hj hn).mono inter_subset_right inter_subset_right
  · exact fun i _ => (hA.inter (hS.smul i)).measurableSet

  · exact fun _ _ => measure_ne_top μ _

lemma LocalBound.sum (hl : LocalBound μ U c) (hS : IsCompact S)
    (h1 : 1 ∈ S) (hi : S⁻¹ = S) (hs : S ⊆ U)
    (hA : IsCompact A) (hY : IsCompact Y) {y : G} (hy : Y ⊆ y • S)
    (D : Finset G) (ha : A ⊆ (D : Set G)*S)
    (hd : (D : Set G).PairwiseDisjoint (fun d => d • (S^2)))
    (hm : ∀ i ∈ D, μ.real (A ∩ i • S) ≤ μ.real Y) :
    c * μ.real A ≤ μ.real (A * Y⁻¹) := by
  have hsub : S ⊆ S^2 := by
    simpa only [pow_one] using pow_subset_pow_right h1 (show 1 ≤ 2 by norm_num)
  have hd' : (D : Set G).PairwiseDisjoint (fun d => d • S) :=
    fun _ hi _ hj hn => (hd hi hj hn).mono (smul_set_mono hsub) (smul_set_mono hsub)
  let P := fun i : G => (A ∩ i • S) * Y⁻¹
  have hdis : (D : Set G).PairwiseDisjoint P := by
    have he (i z : G) (hz : z ∈ P i) : z*y ∈ i • (S^2) := by
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
      obtain ⟨s,hsi,rfl⟩ := mem_smul_set.mp ha.2
      obtain ⟨t,ht,hbt⟩ := mem_smul_set.mp (hy (mem_inv.mp hb))
      have hb' : b = (y*t)⁻¹ := by rw [← smul_eq_mul,hbt,inv_inv]
      have ht' := inv_mem_inv.mpr ht
      rw [hi] at ht'
      rw [sq]
      refine mem_smul_set.mpr ⟨_,mul_mem_mul hsi ht',?_⟩
      simp only [smul_eq_mul,hb',mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
    exact fun i hi j hj hn => disjoint_left.mpr fun z hzi hzj =>
      disjoint_left.mp (hd hi hj hn) (he i z hzi) (he j z hzj)
  have hu : (⋃ i ∈ D, P i) ⊆ A * Y⁻¹ :=
    iUnion₂_subset fun _ _ => mul_subset_mul_right inter_subset_left
  refine le_trans ?_ (measureReal_mono hu)
  rw [measureReal_biUnion_finset hdis (fun i _ => ((hA.inter (hS.smul i)).mul hY.inv).measurableSet),
    sum_pieces hA hS D ha hd', Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hv := hl.translate (hA.inter (hS.smul i)) hY
    (inter_subset_right.trans (smul_set_mono (a := i) hs)) (hy.trans (smul_set_mono hs))
  rwa [min_eq_left (hm i hi)] at hv

/-- No loss in the constant when assembling separated pieces. -/
theorem LocalBound.assemble (hl : LocalBound μ U c) (hA : IsCompact A)
    (ha : A.Nonempty) (hS : IsCompact S) (h1 : 1 ∈ S) (hi : S⁻¹ = S)
    (F : Finset G) (hf : A ∪ A⁻¹ ⊆ (F : Set G)*S)
    {N : ℕ} (hn : F.card ≤ N) (hs : S^(5^N) ⊆ U) :
    c * μ.real A ≤ μ.real (A*A) := by
  obtain ⟨T,D,ht,hit,hsub,hcov,hd,n,rfl⟩ := regroup N h1 hi F hn hf
  have hk := pow_compact hS n
  have hca := subset_union_left.trans hcov
  have hcb := subset_union_right.trans hcov
  have hne : D.Nonempty := by
    obtain ⟨a,ha⟩ := ha
    obtain ⟨d,hd,_⟩ := mem_mul.mp (hca ha)
    exact ⟨d,hd⟩
  obtain ⟨i,hi,hmi⟩ := D.exists_max_image (fun i => μ.real (A ∩ i • S^n)) hne
  obtain ⟨j,hj,hmj⟩ := D.exists_max_image (fun j => μ.real (A⁻¹ ∩ j • S^n)) hne
  rcases le_total (μ.real (A ∩ i • S^n)) (μ.real (A⁻¹ ∩ j • S^n)) with hab|hab
  · have he := hl.sum hk ht hit (hsub.trans hs) hA (hA.inv.inter (hk.smul j))
      inter_subset_right D hca hd (fun d h => (hmi d h).trans hab)
    refine he.trans (measureReal_mono (mul_subset_mul_left ?_))
    exact fun x hx => by simpa using (mem_inv.mp (mem_inv.mp hx).1)
  · have he := hl.sum hk ht hit (hsub.trans hs) hA.inv (hA.inter (hk.smul i))
      inter_subset_right D hcb hd (fun d h => (hmj d h).trans hab)
    rw [real_inv μ hA,← real_inv μ (hA.inv.mul (hA.inter (hk.smul i)).inv),
      mul_inv_rev,inv_inv,inv_inv] at he
    exact he.trans (measureReal_mono (mul_subset_mul_right inter_subset_left))

variable [CompactSpace G]

/-- The geometric input left over after the covering and regrouping steps. -/
def TubeCover (μ : Measure G) (c δ : ℝ) : Prop :=
  ∀ H : Set G, IsCompact H → Approximate H (128*8192^5) →
    0 < μ.real H → μ.real H < δ →
    ∃ (S U : Set G) (D : Finset G), IsCompact S ∧ 1 ∈ S ∧ S⁻¹ = S ∧
      H ⊆ (D : Set G)*S ∧ S^(5^(18432*D.card)) ⊆ U ∧ LocalBound μ U c

theorem TubeCover.compact {δ : ℝ} (ht : TubeCover μ c δ) (hc : c ≤ 4)
    (hA : IsCompact A) (ha : 0 < μ.real A) (hs : μ.real A < δ / (8192^2 * 64)) :
    c * μ.real A ≤ μ.real (A*A) := by
  classical
  by_contra! hd
  obtain ⟨H,hH,happ,hl,hu,_,L,R,_,_,hL,hR,hca,hcb⟩ :=
    small_doubling μ hA.measurableSet ha (by nlinarith)
  obtain ⟨S,U,D,hS,h1,hi,hcD,hsub,hlocal⟩ := ht H hH happ (by linarith)
    (hu.trans_lt (by linarith [(lt_div_iff₀ (by norm_num : (0 : ℝ) < 8192^2 * 64)).mp hs]))
  have hcov : A ∪ A⁻¹ ⊆ (↑((L ∪ R⁻¹)*D) : Set G)*S := by
    rw [Finset.coe_mul,Finset.coe_union,Finset.coe_inv,mul_assoc]
    refine Subset.trans ?_ (mul_subset_mul_left hcD)
    rw [union_mul]
    have he := inv_subset_inv.mpr hcb
    rw [mul_inv_rev,happ.2.1] at he
    exact union_subset_union hca he
  have hn : ((L ∪ R⁻¹)*D).card ≤ 18432 * D.card := by
    refine Finset.card_mul_le.trans (Nat.mul_le_mul_right _ ?_)
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_inv]
    omega
  exact hd.not_ge (hlocal.assemble hA (ne_of_pos μ ha) hS h1 hi _ hcov hn hsub)

attribute [local instance] soTopologicalGroup soSecondCountable Rotation.soCompact

/-- A sufficiently small approximate subgroup need only fit a cover by
narrow enough translates of *some* region supporting the local estimate. -/
theorem green_of_tube_cover (μ : Measure Green78Open.SO3)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (ht : ∀ ε : ℝ, 0 < ε → ε < 3 → ∃ δ : ℝ, 0 < δ ∧ TubeCover μ (4-ε) δ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set Green78Open.SO3, IsOpen A →
      μ.real A < δ → (4 - ε) * μ.real A ≤ μ.real (A * A) := by
  intro ε hε
  by_cases hb : 3 ≤ ε
  · exact ⟨1,one_pos,fun A _ _ => Green78Open.bound_of_three_le μ hb A⟩
  obtain ⟨δ,hδ,h⟩ := ht ε hε (lt_of_not_ge hb)
  refine ⟨δ / (8192^2*64),by positivity,fun A hA hs => ?_⟩
  exact Green78Open.measurable_of_compact μ (by linarith)
    (fun _ hk hp hu => h.compact (by linarith) hk hp hu) hA.measurableSet hs

end Green78Cover

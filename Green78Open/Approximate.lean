module

public import Expansion

/-!
# A common approximate subgroup for both sides of a small-doubling set

This is the covering step in Machado (arXiv:2401.14062, Proposition 3.2),
specialised to the equal-set case of Green78.green_78. We use the popular
differences argument of Tao. The constants below are explicit and uniform.
The covers include *every* point of the original measurable set.
-/

@[expose] public section

open MeasureTheory Pointwise Set Green78Compact

namespace Green78Cover

variable {G : Type*} [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [Group G] [IsTopologicalGroup G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {A K S X Y : Set G}

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
lemma pow_compact (hS : IsCompact S) (n : ℕ) : IsCompact (S ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isCompact_singleton
  | succ n ih => rw [pow_succ]; exact ih.mul hS

/-- A high-overlap set controls arbitrary products obtained by inserting it
between two sets. Setting S to the singleton identity gives Ruzsa's triangle
inequality. -/
lemma overlap_product (hK : IsCompact K) (hS : IsCompact S)
    (hX : IsCompact X) (hY : IsCompact Y) {t : ℝ} (ht : 0 ≤ t)
    (hs : ∀ s ∈ S, t ≤ μ.real (K ∩ s • K)) :
    t * μ.real (X * S * Y⁻¹) ≤ μ.real (X*K) * μ.real (Y*K) := by
  let P := X * S * Y⁻¹
  have hp : MeasurableSet P := ((hX.mul hS).mul hY.inv).measurableSet
  have h : ∫⁻ z, P.indicator (fun _ => ENNReal.ofReal t) z ∂μ ≤
      ∫⁻ z, μ ((X*K) ∩ z • (Y*K)) ∂μ := by
    apply lintegral_mono
    intro z
    by_cases hz : z ∈ P
    · rw [indicator_of_mem hz]
      apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr
      obtain ⟨_,⟨x,hx,s,hs',rfl⟩,y,hy,rfl⟩ := hz
      have hsub : x • (K ∩ s • K) ⊆ (X*K) ∩ (x*s*y) • (Y*K) := by
        intro a ha
        obtain ⟨b,⟨hb,hb'⟩,rfl⟩ := mem_smul_set.mp ha
        obtain ⟨c,hc,rfl⟩ := mem_smul_set.mp hb'
        refine ⟨mul_mem_mul hx hb,mem_smul_set.mpr ⟨_,mul_mem_mul (mem_inv.mp hy) hc,?_⟩⟩
        simp only [smul_eq_mul,mul_assoc,mul_inv_cancel_left]
      have hu := measureReal_mono (μ := μ) hsub
      rw [real_smul] at hu
      exact (hs s hs').trans hu
    · rw [indicator_of_notMem hz]
      exact zero_le
  rw [lintegral_indicator hp,setLIntegral_const,
    avg μ (hY.mul hK) (hX.mul hK).measurableSet] at h
  have he := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal ht,ENNReal.toReal_mul] at he
  rw [← real_inv μ (hY.mul hK)]
  exact he

lemma triangle (hK : IsCompact K) (hX : IsCompact X) (hY : IsCompact Y) :
    μ.real K * μ.real (X * Y⁻¹) ≤ μ.real (X*K) * μ.real (Y*K) := by
  have hs : IsCompact (1 : Set G) := isCompact_singleton
  have hh := overlap_product μ hK hs hX hY (measureReal_nonneg (μ := μ) (s := K))
    (by intro s h; rw [mem_one.mp h,one_smul,inter_self])
  rwa [mul_one] at hh

lemma popular_mass (hK : IsCompact K) (hk : 0 < μ.real K)
    (hd : μ.real (K * K⁻¹) ≤ 64 * μ.real K) (hS : IsCompact S)
    (hs : ∀ x, μ.real K / 128 ≤ μ.real (K ∩ x • K) → x ∈ S) :
    μ.real K / 2 ≤ μ.real S := by
  let t := μ.real K / 128
  let T := K * K⁻¹
  have ht : 0 ≤ t := by unfold t; positivity
  have hm : MeasurableSet T := (hK.mul hK.inv).measurableSet
  have he : ∫⁻ x, μ (K ∩ x • K) ∂μ ≤ ∫⁻ x, S.indicator (fun _ => μ K) x +
      T.indicator (fun _ => ENNReal.ofReal t) x ∂μ := by
    apply lintegral_mono
    intro x
    dsimp only
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact le_add_right (measure_mono inter_subset_left)
    by_cases hy : x ∈ T
    · rw [indicator_of_mem hy]
      apply le_add_left
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (K ∩ x • K))]
      exact ENNReal.ofReal_le_ofReal (le_of_not_ge (mt (hs x) hx))
    have hz : K ∩ x • K = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz,hz'⟩
      obtain ⟨y,hy',rfl⟩ := mem_smul_set.mp hz'
      exact hy ⟨_,hz,_,inv_mem_inv.mpr hy',mul_inv_cancel_right x y⟩
    rw [hz,measure_empty]
    exact zero_le
  rw [avg μ hK hK.measurableSet,
    lintegral_add_left (measurable_const.indicator hS.measurableSet),
    lintegral_indicator hS.measurableSet,lintegral_indicator hm,
    setLIntegral_const,setLIntegral_const] at he
  have h₁ := ENNReal.mul_ne_top (measure_ne_top μ K) (measure_ne_top μ S)
  have h₂ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ T) (a := ENNReal.ofReal t)
  have hu := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩) he
  rw [ENNReal.toReal_add h₁ h₂,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ht] at hu
  change μ.real K * μ.real K⁻¹ ≤ μ.real K * μ.real S + μ.real K / 128 * μ.real (K*K⁻¹) at hu
  rw [real_inv μ hK] at hu
  apply le_of_mul_le_mul_left _ hk
  nlinarith [mul_le_mul_of_nonneg_left hd hk.le]

/-- The mass of every power of the popular difference set is bounded,
uniformly as the original set shrinks. -/
lemma popular_powers (hK : IsCompact K) (hk : 0 < μ.real K)
    (hd : μ.real (K⁻¹ * K) ≤ 64 * μ.real K) (hS : IsCompact S)
    (hi : S⁻¹ = S) (hs : ∀ s ∈ S, μ.real K / 128 ≤ μ.real (K ∩ s • K)) (n : ℕ) :
    μ.real (S ^ n) ≤ 8192 ^ n * 64 * μ.real K := by
  have bound (m : ℕ) : μ.real (K⁻¹ * S ^ m * K) ≤ 8192 ^ m * 64 * μ.real K := by
    induction m with
    | zero => simpa using hd
    | succ m ih =>
      have he := overlap_product μ hK hS hK.inv (hK.inv.mul (pow_compact hS m))
        (by positivity) hs
      rw [mul_inv_rev,← inv_pow,hi,inv_inv,← mul_assoc,mul_assoc K⁻¹ S,
        ← pow_succ',pow_succ] at he
      apply le_of_mul_le_mul_left _ (show 0 < μ.real K / 128 by positivity)
      refine he.trans ((mul_le_mul hd ih measureReal_nonneg (by positivity)).trans ?_)
      rw [pow_succ]
      exact le_of_eq (by ring)
  obtain ⟨k,hk'⟩ := ne_of_pos μ hk
  have hr := right_bound (A := K) (B := S ^ n) μ ⟨k,hk'⟩
  rw [← real_inv μ (hK.inv.mul (pow_compact hS n)),mul_inv_rev,← inv_pow,hi,inv_inv] at hr
  simp only [mul_assoc] at bound ⊢
  exact hr.trans ((right_bound μ ⟨k,hk'⟩).trans (bound n))

omit [SecondCountableTopology G] in
/-- Ruzsa covering, with hypotheses needed only on finite subsets. -/
lemma covering (hS : IsCompact S) (hs : 0 < μ.real S) (hi : S⁻¹ = S) (N : ℕ)
    (hb : ∀ F : Finset G, (F : Set G) ⊆ A → μ.real ((F : Set G) * S) ≤ N * μ.real S) :
    ∃ F : Finset G, (F : Set G) ⊆ A ∧ F.card ≤ N ∧ A ⊆ (F : Set G) * (S ^ 2) := by
  classical
  by_contra! hn
  have step (n : ℕ) (hle : n ≤ N+1) : ∃ F : Finset G, (F : Set G) ⊆ A ∧ F.card = n ∧
      μ.real ((F : Set G) * S) = n * μ.real S := by
    induction n with
    | zero => exact ⟨∅,by simp,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨F,hF,hc,hm⟩ := ih (by omega)
      obtain ⟨x,hx,hx'⟩ := not_subset.mp (hn F hF (by omega))
      have hd : Disjoint ((F : Set G) * S) (x • S) := by
        refine disjoint_left.mpr ?_
        rintro _ ⟨f,hf,s,hs',rfl⟩ hy
        obtain ⟨t,ht,he⟩ := mem_smul_set.mp hy
        have ht' := inv_mem_inv.mpr ht
        rw [hi] at ht'
        apply hx'
        rw [sq]
        exact ⟨f,hf,_,mul_mem_mul hs' ht',by dsimp only at he ⊢; rw [← mul_assoc,← he,smul_eq_mul,mul_inv_cancel_right]⟩
      have hxf : x ∉ F := by
        intro h
        obtain ⟨s,hss⟩ := ne_of_pos μ hs
        exact disjoint_left.mp hd (mul_mem_mul (show x ∈ (F : Set G) from h) hss)
          (mem_smul_set.mpr ⟨s,hss,rfl⟩)
      refine ⟨insert x F,by rw [Finset.coe_insert]; exact insert_subset hx hF,
        by rw [Finset.card_insert_of_notMem hxf,hc],?_⟩
      have he : (↑(insert x F) : Set G) * S = (F : Set G) * S ∪ x • S := by
        rw [Finset.coe_insert,insert_eq,union_mul,union_comm,singleton_mul]
        rfl
      rw [he,measureReal_union hd (hS.smul x).measurableSet,real_smul,hm,Nat.cast_succ]
      ring
  obtain ⟨F,hF,_,hm⟩ := step (N+1) le_rfl
  rw [Nat.cast_succ] at hm
  linarith [hb F hF]

/-- The square of S is covered by finitely many of its own translates. -/
def Approximate {G : Type*} [Group G] (S : Set G) (N : ℕ) : Prop :=
  1 ∈ S ∧ S⁻¹ = S ∧ ∃ F : Finset G, F.card ≤ N ∧ S*S ⊆ (F : Set G)*S

/-- Bound the product of a compact set X and a popular difference set S
using the original product X*K. -/
lemma popular_product (hK : IsCompact K) (hk : 0 < μ.real K)
    (hS : IsCompact S) (hs : ∀ s ∈ S, μ.real K / 128 ≤ μ.real (K ∩ s • K))
    (hX : IsCompact X) :
    μ.real (X*S) ≤ 128 * μ.real (X*K) := by
  have he := overlap_product μ hK hS hX (show IsCompact (1 : Set G) from isCompact_singleton)
    (by positivity) hs
  rw [inv_one,mul_one,one_mul] at he
  apply le_of_mul_le_mul_left _ hk
  linarith

/-- Extract one compact approximate subgroup controlling the full set A
on both sides. The powers and covers are uniform in A, even if A contains
points outside the support of its restricted Haar measure. -/
theorem small_doubling [CompactSpace G] (hA : MeasurableSet A)
    (ha : 0 < μ.real A) (hd : μ.real (A*A) ≤ 4 * μ.real A) :
    ∃ H : Set G, IsCompact H ∧ Approximate H (128*8192^5) ∧
      μ.real A / 4 ≤ μ.real H ∧ μ.real H ≤ (8192:ℝ)^2 * 64 * μ.real A ∧
      (∀ n : ℕ, μ.real (H^n) ≤ (8192:ℝ)^(2*n) * 64 * μ.real A) ∧
      ∃ L R : Finset G, (L : Set G) ⊆ A ∧ (R : Set G) ⊆ A ∧
        L.card ≤ 2048 ∧ R.card ≤ 16384 ∧ A ⊆ (L : Set G)*H ∧ A ⊆ H*(R : Set G) := by
  classical
  obtain ⟨K,hKA,hK,hk'⟩ := hA.exists_lt_isCompact
    ((ENNReal.ofReal_lt_iff_lt_toReal (by positivity : 0 ≤ μ.real A / 2) (measure_ne_top μ A)).mpr
      (by change μ.real A / 2 < μ.real A; linarith))
  have hka : μ.real A / 2 < μ.real K :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top μ K)).mp hk'
  have hk : 0 < μ.real K := by linarith
  have hle := measureReal_mono (μ := μ) hKA
  have hmul {B C : Set G} (hb : B ⊆ A) (hc : C ⊆ A) : μ.real (B*C) ≤ 8 * μ.real K :=
    (measureReal_mono (mul_subset_mul hb hc)).trans (by linarith)
  have hdiff : μ.real (K*K⁻¹) ≤ 64 * μ.real K := by
    apply le_of_mul_le_mul_left _ hk
    refine (triangle μ hK hK hK).trans ?_
    nlinarith [mul_self_le_mul_self measureReal_nonneg (hmul hKA hKA)]
  have hinv {B : Set G} (hb : IsCompact B) (hb' : B ⊆ A) :
      μ.real (B⁻¹*K) ≤ 64 * μ.real K := by
    have he := triangle μ hK.inv hb.inv hK.inv
    rw [inv_inv,real_inv μ hK,← mul_inv_rev,← mul_inv_rev,
      real_inv μ (hK.mul hb),real_inv μ (hK.mul hK)] at he
    apply le_of_mul_le_mul_left _ hk
    refine he.trans ((mul_le_mul (hmul hKA hb') (hmul hKA hKA)
      measureReal_nonneg (by positivity)).trans ?_)
    exact le_of_eq (by ring)
  let S := {s | loss μ K s ≤ μ.real K - μ.real K / 128}
  have hS : IsCompact S := (isClosed_le (continuous_loss μ hK) continuous_const).isCompact
  have he (s : G) : s ∈ S ↔ μ.real K / 128 ≤ μ.real (K ∩ s • K) :=
    sub_le_sub_iff_left _
  have hs (s : G) (h : s ∈ S) := (he s).mp h
  have hi : S⁻¹ = S := by ext; simp [S,loss_inv]
  have h1 : (1 : G) ∈ S := by simp only [S,mem_ofPred_eq,loss_one]; linarith
  have hl := popular_mass μ hK hk hdiff hS (fun x => (he x).mpr)
  have hp : 0 < μ.real S := by linarith
  have hu := popular_powers μ hK hk (hinv hK hKA) hS hi hs
  have hu' (n : ℕ) : μ.real (S^n) ≤ 8192^n * 64 * μ.real A :=
    (hu n).trans (mul_le_mul_of_nonneg_left hle (by positivity))
  have hh : (S^2)⁻¹ = S^2 := by rw [← inv_pow,hi]
  have hsub : S ⊆ S^2 := by
    rw [sq]
    intro s hs'
    exact ⟨s,hs',1,h1,mul_one _⟩
  refine ⟨S^2,pow_compact hS 2,⟨hsub h1,hh,?_⟩,?_,hu' 2,?_,?_⟩
  · obtain ⟨F,_,hf,hcov⟩ := covering μ (A := S^2*S^2) hS hp hi (128*8192^5) (by
      intro F hF
      refine (measureReal_mono (mul_subset_mul_right hF)).trans ?_
      rw [← pow_add,← pow_succ]
      refine (hu 5).trans ?_
      push_cast
      linarith)
    exact ⟨F,hf,hcov⟩
  · linarith [measureReal_mono (μ := μ) hsub]
  · intro n
    rw [← pow_mul]
    exact hu' _
  obtain ⟨L,hL,hlc,hlcov⟩ := covering μ (A := A) hS hp hi 2048 (by
    intro F hF
    refine (popular_product μ hK hk hS hs F.finite_toSet.isCompact).trans ?_
    push_cast
    linarith [hmul hF hKA])
  obtain ⟨R,hR,hrc,hrcov⟩ := covering μ (A := A⁻¹) hS hp hi 16384 (by
    intro F hF
    refine (popular_product μ hK hk hS hs F.finite_toSet.isCompact).trans ?_
    have hb : (F : Set G)⁻¹ ⊆ A := by
      intro x hx
      simpa using (mem_inv.mp (hF (mem_inv.mp hx)))
    have hu₁ := hinv F.finite_toSet.isCompact.inv hb
    rw [inv_inv] at hu₁
    push_cast
    linarith)
  refine ⟨L,R⁻¹,hL,?_,hlc,by rwa [Finset.card_inv],hlcov,?_⟩
  · rw [Finset.coe_inv]
    intro x hx
    simpa using (mem_inv.mp (hR (mem_inv.mp hx)))
  · rw [Finset.coe_inv,← hh,← mul_inv_rev]
    exact fun x hx => mem_inv.mpr (hrcov (inv_mem_inv.mpr hx))

end Green78Cover

/-
Adapted from Erdos1085/UnitCircles.lean by Ryan Bethencourt (rbethencourt), Apache-2.0.
https://github.com/rbethencourt/erdos-1085-unit-distances-proof
Revision 4b7cb0ba0856dcfec5817d2fc30ac48b666b3968.
Changes: retained Part 3 only, replaced semicircles with general graphs
and their intersection and continuity hypotheses. Updated imports and namespace.
-/
module

public import Solution.CurveCrossingNumber

/-!
# Incidences on a family of graphs with pairwise unique intersections
-/

@[expose] public section

namespace Erdos956Upper

open scoped Classical

/-- Each graph may be empty, or defined only on an interval. -/
structure Family where
  onCurve : Pt → Pt → Prop
  height : Pt → ℝ → ℝ
  value : ∀ {c u}, onCurve c u → u.2 = height c u.1
  between : ∀ {c u w}, onCurve c u → onCurve c w →
    ∀ {x}, x ∈ Set.Icc u.1 w.1 → onCurve c (x, height c x)
  cont : ∀ {c u w}, onCurve c u → onCurve c w → ContinuousOn (height c) (Set.Icc u.1 w.1)
  unique : ∀ {c d u w}, c ≠ d → onCurve c u → onCurve c w →
    onCurve d u → onCurve d w → u = w

section SortedUpperArcs

variable (A : Family) {n : ℕ} (v : Fin n → Pt)

/-- Indices of points lying on the curve indexed by `v c`. -/
noncomputable def upperSet (v : Fin n → Pt) (c : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => A.onCurve (v c) (v i)

/-- `(i, j)` is a consecutive arc along the curve indexed by `v c`. -/
def IsConsecArc (v : Fin n → Pt) (c i j : Fin n) : Prop :=
  i ∈ upperSet A v c ∧ j ∈ upperSet A v c ∧ i < j ∧
    ∀ k : Fin n, i < k → k < j → k ∉ upperSet A v c

/-- All consecutive arcs on the curve indexed by `v c`. -/
noncomputable def consecArcsOf (v : Fin n → Pt) (c : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => IsConsecArc A v c e.1 e.2

/-- All curve consecutive arcs across all centers `c : Fin n`. -/
noncomputable def allUpperArcs (v : Fin n → Pt) : Finset (Fin n × Fin n) :=
  Finset.univ.biUnion (consecArcsOf A v)

lemma card_upperSet_le_consecArcsOf_add_one (c : Fin n) :
    (upperSet A v c).card ≤ (consecArcsOf A v c).card + 1 := by
  let S := upperSet A v c
  let m := S.card
  let emb : Fin m ↪o Fin n := S.orderEmbOfFin rfl
  let step : Fin (m - 1) → Fin n × Fin n := fun r =>
    (emb ⟨r.1, by omega⟩, emb ⟨r.1 + 1, by omega⟩)
  have hstep_inj : Function.Injective step := by
    intro r₁ r₂ h
    simp only [step, Prod.mk.injEq] at h
    have := congrArg Fin.val (emb.injective h.1)
    exact Fin.ext (by simpa using this)
  have hstep_mem : ∀ r : Fin (m - 1), step r ∈ consecArcsOf A v c := by
    intro r
    rw [consecArcsOf, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.orderEmbOfFin_mem S rfl _, Finset.orderEmbOfFin_mem S rfl _, ?_, ?_⟩
    · exact emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.1))
    · intro k hk1 hk2 hkS
      have hk_range : k ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin S rfl]; exact hkS
      obtain ⟨t, ht⟩ := hk_range
      rw [← ht] at hk1 hk2
      have h1 : r.1 < t.1 := emb.lt_iff_lt.mp hk1
      have h2 : t.1 < r.1 + 1 := emb.lt_iff_lt.mp hk2
      omega
  have hsub : (Finset.univ : Finset (Fin (m - 1))).image step ⊆ consecArcsOf A v c := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
    exact hstep_mem r
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hstep_inj, Finset.card_fin] at hle
  change m ≤ (consecArcsOf A v c).card + 1
  omega

lemma consecArc_center_unique (hv : StrictMono fun i => (v i).1)
    {c₁ c₂ i j : Fin n} (h1 : IsConsecArc A v c₁ i j) (h2 : IsConsecArc A v c₂ i j) :
    c₁ = c₂ := by
  by_contra hcne
  have hvc : v c₁ ≠ v c₂ := fun h => hcne (hv.injective (congrArg Prod.fst h))
  have h1i : A.onCurve (v c₁) (v i) := (Finset.mem_filter.mp h1.1).2
  have h1j : A.onCurve (v c₁) (v j) := (Finset.mem_filter.mp h1.2.1).2
  have h2i : A.onCurve (v c₂) (v i) := (Finset.mem_filter.mp h2.1).2
  have h2j : A.onCurve (v c₂) (v j) := (Finset.mem_filter.mp h2.2.1).2
  have heq := A.unique hvc h1i h1j h2i h2j
  exact ne_of_lt (hv h1.2.2.1) (congrArg Prod.fst heq)

lemma consecArcsOf_pairwiseDisjoint (hv : StrictMono fun i => (v i).1) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) (consecArcsOf A v) := by
  intro c₁ _ c₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro e h1 h2
  exact hne (consecArc_center_unique A v hv
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)

lemma sum_card_upperSet_le (hv : StrictMono fun i => (v i).1) :
    ∑ c : Fin n, (upperSet A v c).card ≤ (allUpperArcs A v).card + n := by
  have hall : (allUpperArcs A v).card = ∑ c : Fin n, (consecArcsOf A v c).card :=
    Finset.card_biUnion (consecArcsOf_pairwiseDisjoint A v hv)
  calc ∑ c : Fin n, (upperSet A v c).card
      ≤ ∑ c : Fin n, ((consecArcsOf A v c).card + 1) :=
        Finset.sum_le_sum fun c _ => card_upperSet_le_consecArcsOf_add_one A v c
    _ = (∑ c : Fin n, (consecArcsOf A v c).card) + ∑ _c : Fin n, 1 := Finset.sum_add_distrib
    _ = (allUpperArcs A v).card + n := by rw [hall]; simp

/-- The unique center index of a consecutive arc `e ∈ allUpperArcs A v` (defaulting to `e.1`). -/
noncomputable def arcCenterIdx (v : Fin n → Pt) (e : Fin n × Fin n) : Fin n :=
  if h : ∃ c : Fin n, IsConsecArc A v c e.1 e.2 then Classical.choose h else e.1

lemma arcCenterIdx_spec {e : Fin n × Fin n} (he : e ∈ allUpperArcs A v) :
    IsConsecArc A v (arcCenterIdx A v e) e.1 e.2 := by
  have hex : ∃ c : Fin n, IsConsecArc A v c e.1 e.2 := by
    rcases Finset.mem_biUnion.mp he with ⟨c, _, hc⟩
    exact ⟨c, (Finset.mem_filter.mp hc).2⟩
  simp only [arcCenterIdx, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- The ordinate of the graph containing this arc. -/
noncomputable def arcEdgeY (v : Fin n → Pt) (e : Fin n × Fin n) (x : ℝ) : ℝ :=
  A.height (v (arcCenterIdx A v e)) x

/-- Two consecutive arcs on the same curve whose open `x`-intervals overlap must be
identical. -/
lemma consecArc_eq_of_overlap (hv : StrictMono fun i => (v i).1)
    {c : Fin n} {e₁ e₂ : Fin n × Fin n}
    (h1 : IsConsecArc A v c e₁.1 e₁.2) (h2 : IsConsecArc A v c e₂.1 e₂.2)
    {x : ℝ} (h1l : (v e₁.1).1 < x) (h1r : x < (v e₁.2).1)
    (h2l : (v e₂.1).1 < x) (h2r : x < (v e₂.2).1) :
    e₁ = e₂ := by
  have h12 : e₁.1 < e₂.2 := hv.lt_iff_lt.mp (lt_trans h1l h2r)
  have h21 : e₂.1 < e₁.2 := hv.lt_iff_lt.mp (lt_trans h2l h1r)
  have hleft : e₁.1 = e₂.1 := by
    rcases lt_trichotomy e₁.1 e₂.1 with hlt | heq | hgt
    · exact absurd h2.1 (h1.2.2.2 e₂.1 hlt h21)
    · exact heq
    · exact absurd h1.1 (h2.2.2.2 e₁.1 hgt h12)
  have hright : e₁.2 = e₂.2 := by
    rcases lt_trichotomy e₁.2 e₂.2 with hlt | heq | hgt
    · exact absurd h1.2.1 (h2.2.2.2 e₁.2 (hleft ▸ h1.2.2.1) hlt)
    · exact heq
    · exact absurd h2.2.1 (h1.2.2.2 e₂.2 (hleft.symm ▸ h2.2.2.1) hgt)
  exact Prod.ext hleft hright

lemma on_arcEdgeY
    {e : Fin n × Fin n} (he : e ∈ allUpperArcs A v)
    {x : ℝ} (hx1 : (v e.1).1 < x) (hx2 : x < (v e.2).1) :
    A.onCurve (v (arcCenterIdx A v e)) (x, arcEdgeY A v e x) := by
  have hspec := arcCenterIdx_spec A v he
  exact A.between (Finset.mem_filter.mp hspec.1).2
    (Finset.mem_filter.mp hspec.2.1).2 ⟨hx1.le, hx2.le⟩

/-- The curve consecutive arcs form a `ProperCurveDrawing` (every crossing pair is
automatically vertex-disjoint by uniqueness of intersections). -/
lemma properCurveDrawing_allUpperArcs (hv : StrictMono fun i => (v i).1) :
    ProperCurveDrawing v (allUpperArcs A v) (arcEdgeY A v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    exact (arcCenterIdx_spec A v he).2.2.1
  · intro e he
    have hspec := arcCenterIdx_spec A v he
    exact A.cont (Finset.mem_filter.mp hspec.1).2 (Finset.mem_filter.mp hspec.2.1).2
  · intro e he
    have hspec := arcCenterIdx_spec A v he
    exact (A.value (Finset.mem_filter.mp hspec.1).2).symm
  · intro e he
    have hspec := arcCenterIdx_spec A v he
    exact (A.value (Finset.mem_filter.mp hspec.2.1).2).symm
  · intro e he k hk1 hk2 heq
    have hspec := arcCenterIdx_spec A v he
    have hon := on_arcEdgeY A v he (hv hk1) (hv hk2)
    have hpt : ((v k).1, arcEdgeY A v e (v k).1) = v k := Prod.ext rfl heq
    rw [hpt] at hon
    exact hspec.2.2.2 k hk1 hk2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hon⟩)
  · intro e₁ he₁ e₂ he₂ hcr
    rcases hcr with ⟨hne, x, h1l, h1r, h2l, h2r, hy⟩
    have hspec1 := arcCenterIdx_spec A v he₁
    have hspec2 := arcCenterIdx_spec A v he₂
    have hc_ne : arcCenterIdx A v e₁ ≠ arcCenterIdx A v e₂ := by
      intro hc_eq
      rw [hc_eq] at hspec1
      exact hne (consecArc_eq_of_overlap A v hv hspec1 hspec2 h1l h1r h2l h2r)
    have hvc_ne : v (arcCenterIdx A v e₁) ≠ v (arcCenterIdx A v e₂) :=
      fun h => hc_ne (hv.injective (congrArg Prod.fst h))
    have hz1 : A.onCurve (v (arcCenterIdx A v e₁)) (x, arcEdgeY A v e₁ x) :=
      on_arcEdgeY A v he₁ h1l h1r
    have hz2 : A.onCurve (v (arcCenterIdx A v e₂)) (x, arcEdgeY A v e₁ x) := by
      rw [hy]; exact on_arcEdgeY A v he₂ h2l h2r
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have hu1' : A.onCurve (v (arcCenterIdx A v e₁)) (v u) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
      rcases hu1 with rfl | rfl
      · exact (Finset.mem_filter.mp hspec1.1).2
      · exact (Finset.mem_filter.mp hspec1.2.1).2
    have hu2' : A.onCurve (v (arcCenterIdx A v e₂)) (v u) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu2
      rcases hu2 with rfl | rfl
      · exact (Finset.mem_filter.mp hspec2.1).2
      · exact (Finset.mem_filter.mp hspec2.2.1).2
    have hzu := A.unique hvc_ne hz1 hu1' hz2 hu2'
    have hzx : x = (v u).1 := congrArg Prod.fst hzu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
    rcases hu1 with rfl | rfl <;> linarith

/-- Every pair of distinct curves produces at most one crossing, so
`2 * cr(E) ≤ n²`. -/
lemma two_mul_curveCrossingNumber_allUpperArcs_le (hv : StrictMono fun i => (v i).1) :
    2 * curveCrossingNumber v (arcEdgeY A v) (allUpperArcs A v) ≤ n * n := by
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  have h2pairs : 2 * pairs.card ≤ n * n := by
    let pairsRev : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.2 < p.1
    have hdisj : Disjoint pairs pairsRev := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [pairs, pairsRev, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    have hcard_eq : pairsRev.card = pairs.card := by
      have himg : pairs.image Prod.swap = pairsRev := by
        ext ⟨a, b⟩
        simp only [Finset.mem_image, pairs, pairsRev, Finset.mem_filter, Finset.mem_univ, true_and,
          Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
        exact ⟨fun ⟨x, y, hlt, h1, h2⟩ => by subst h1; subst h2; exact hlt,
          fun hlt => ⟨b, a, hlt, rfl, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ Prod.swap_injective]
    have hsub : pairs ∪ pairsRev ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hcard_eq, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at hle
    omega
  -- Map each crossing pair `s(e₁, e₂)` to `(min c₁ c₂, max c₁ c₂) ∈ pairs`.
  let mapPair : Sym2 (Fin n × Fin n) → Fin n × Fin n :=
    Sym2.lift ⟨fun e₁ e₂ => (min (arcCenterIdx A v e₁) (arcCenterIdx A v e₂),
                             max (arcCenterIdx A v e₁) (arcCenterIdx A v e₂)),
      fun e₁ e₂ => Prod.ext (min_comm _ _) (max_comm _ _)⟩
  have hmap_mem : ∀ c ∈ curveCrossingPairs v (arcEdgeY A v) (allUpperArcs A v), mapPair c ∈ pairs := by
    intro c hc
    rcases mem_curveCrossingPairs_iff.mp hc with ⟨e₁, he₁, e₂, he₂, hcr, rfl⟩
    rcases hcr with ⟨hne, x, h1l, h1r, h2l, h2r, _⟩
    have hc_ne : arcCenterIdx A v e₁ ≠ arcCenterIdx A v e₂ := by
      intro heq
      have hspec1 := arcCenterIdx_spec A v he₁
      have hspec2 := arcCenterIdx_spec A v he₂
      rw [heq] at hspec1
      exact hne (consecArc_eq_of_overlap A v hv hspec1 hspec2 h1l h1r h2l h2r)
    simp only [pairs, mapPair, Sym2.lift_mk, Finset.mem_filter, Finset.mem_univ, true_and]
    exact min_lt_max.mpr hc_ne
  have hmap_inj : Set.InjOn mapPair (curveCrossingPairs v (arcEdgeY A v) (allUpperArcs A v) : Set _) := by
    intro p₁ hp₁ p₂ hp₂ hpeq
    rcases mem_curveCrossingPairs_iff.mp hp₁ with ⟨e₁, he₁, e₂, he₂, hcr1, rfl⟩
    rcases mem_curveCrossingPairs_iff.mp hp₂ with ⟨f₁, hf₁, f₂, hf₂, hcr2, rfl⟩
    rcases hcr1 with ⟨hne1, x₁, h1l, h1r, h2l, h2r, hy1⟩
    rcases hcr2 with ⟨hne2, x₂, g1l, g1r, g2l, g2r, hy2⟩
    have hspec_e1 := arcCenterIdx_spec A v he₁
    have hspec_e2 := arcCenterIdx_spec A v he₂
    have hspec_f1 := arcCenterIdx_spec A v hf₁
    have hspec_f2 := arcCenterIdx_spec A v hf₂
    set c₁ := arcCenterIdx A v e₁
    set c₂ := arcCenterIdx A v e₂
    set d₁ := arcCenterIdx A v f₁
    set d₂ := arcCenterIdx A v f₂
    have hc_ne : c₁ ≠ c₂ := by
      intro heq
      have h1' := hspec_e1
      rw [heq] at h1'
      exact hne1 (consecArc_eq_of_overlap A v hv h1' hspec_e2 h1l h1r h2l h2r)
    have hvc_ne : v c₁ ≠ v c₂ := fun h => hc_ne (hv.injective (congrArg Prod.fst h))
    simp only [mapPair, Sym2.lift_mk, Prod.mk.injEq] at hpeq
    -- From `(min c₁ c₂, max c₁ c₂) = (min d₁ d₂, max d₁ d₂)`, either `(c₁, c₂) = (d₁, d₂)` or `(d₂, d₁)`.
    have hcases : (c₁ = d₁ ∧ c₂ = d₂) ∨ (c₁ = d₂ ∧ c₂ = d₁) := by
      rcases le_total c₁ c₂ with hle_c | hle_c <;> rcases le_total d₁ d₂ with hle_d | hle_d
      · rw [min_eq_left hle_c, max_eq_right hle_c, min_eq_left hle_d, max_eq_right hle_d] at hpeq
        exact Or.inl hpeq
      · rw [min_eq_left hle_c, max_eq_right hle_c, min_eq_right hle_d, max_eq_left hle_d] at hpeq
        exact Or.inr ⟨hpeq.1, hpeq.2⟩
      · rw [min_eq_right hle_c, max_eq_left hle_c, min_eq_left hle_d, max_eq_right hle_d] at hpeq
        exact Or.inr ⟨hpeq.2, hpeq.1⟩
      · rw [min_eq_right hle_c, max_eq_left hle_c, min_eq_right hle_d, max_eq_left hle_d] at hpeq
        exact Or.inl ⟨hpeq.2, hpeq.1⟩
    have hz1_c1 : A.onCurve (v c₁) (x₁, arcEdgeY A v e₁ x₁) :=
      on_arcEdgeY A v he₁ h1l h1r
    have hz1_c2 : A.onCurve (v c₂) (x₁, arcEdgeY A v e₁ x₁) := by
      rw [hy1]; exact on_arcEdgeY A v he₂ h2l h2r
    have hz2_d1 : A.onCurve (v d₁) (x₂, arcEdgeY A v f₁ x₂) :=
      on_arcEdgeY A v hf₁ g1l g1r
    have hz2_d2 : A.onCurve (v d₂) (x₂, arcEdgeY A v f₁ x₂) := by
      rw [hy2]; exact on_arcEdgeY A v hf₂ g2l g2r
    rcases hcases with ⟨hcd1, hcd2⟩ | ⟨hcd1, hcd2⟩
    · have hz2_c1 : A.onCurve (v c₁) (x₂, arcEdgeY A v f₁ x₂) := hcd1 ▸ hz2_d1
      have hz2_c2 : A.onCurve (v c₂) (x₂, arcEdgeY A v f₁ x₂) := hcd2 ▸ hz2_d2
      have hxeq : x₁ = x₂ :=
        congrArg Prod.fst (A.unique hvc_ne hz1_c1 hz2_c1 hz1_c2 hz2_c2)
      subst hxeq
      have he1_f1 : e₁ = f₁ :=
        consecArc_eq_of_overlap A v hv hspec_e1 (hcd1 ▸ hspec_f1) h1l h1r g1l g1r
      have he2_f2 : e₂ = f₂ :=
        consecArc_eq_of_overlap A v hv hspec_e2 (hcd2 ▸ hspec_f2) h2l h2r g2l g2r
      rw [he1_f1, he2_f2]
    · have hz2_c1 : A.onCurve (v c₁) (x₂, arcEdgeY A v f₁ x₂) := hcd1 ▸ hz2_d2
      have hz2_c2 : A.onCurve (v c₂) (x₂, arcEdgeY A v f₁ x₂) := hcd2 ▸ hz2_d1
      have hxeq : x₁ = x₂ :=
        congrArg Prod.fst (A.unique hvc_ne hz1_c1 hz2_c1 hz1_c2 hz2_c2)
      subst hxeq
      have he1_f2 : e₁ = f₂ :=
        consecArc_eq_of_overlap A v hv hspec_e1 (hcd1 ▸ hspec_f2) h1l h1r g2l g2r
      have he2_f1 : e₂ = f₁ :=
        consecArc_eq_of_overlap A v hv hspec_e2 (hcd2 ▸ hspec_f1) h2l h2r g1l g1r
      rw [he1_f2, he2_f1, Sym2.eq_swap]
  have hle : curveCrossingNumber v (arcEdgeY A v) (allUpperArcs A v) ≤ pairs.card := by
    unfold curveCrossingNumber
    rw [← Finset.card_image_of_injOn hmap_inj]
    refine Finset.card_le_card fun p hp => ?_
    rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩
    exact hmap_mem c hc
  omega

/-- Main sorted curve incidence bound:
`∑ c : Fin n, |upperSet A v c| ≤ 5 * n^(4/3)`. -/
theorem sum_card_upperSet_le_five_mul_rpow (hv : StrictMono fun i => (v i).1) :
    ((∑ c : Fin n, (upperSet A v c).card : ℕ) : ℝ) ≤ 5 * (n : ℝ) ^ (4 / 3 : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hE_bound : ((allUpperArcs A v).card : ℝ) ≤ 4 * (n : ℝ) ^ (4 / 3 : ℝ) := by
    by_cases hdense : 4 * n ≤ (allUpperArcs A v).card
    · have hprop := properCurveDrawing_allUpperArcs A v hv
      have hcr_ineq := curveCrossing_number_ineq_mul hv hprop hdense
      have hcr_le : (2 : ℝ) * (curveCrossingNumber v (arcEdgeY A v) (allUpperArcs A v) : ℝ) ≤
          (n : ℝ) * (n : ℝ) := by
        exact_mod_cast two_mul_curveCrossingNumber_allUpperArcs_le A v hv
      have hcube : ((allUpperArcs A v).card : ℝ) ^ 3 ≤ (4 * (n : ℝ) ^ (4 / 3 : ℝ)) ^ 3 := by
        have hrpow_cube : ((n : ℝ) ^ (4 / 3 : ℝ)) ^ 3 = (n : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nonneg]
          norm_num
        have h32 : ((allUpperArcs A v).card : ℝ) ^ 3 ≤ 32 * (n : ℝ) ^ 4 := by
          have : 64 * (n : ℝ) ^ 2 * (curveCrossingNumber v (arcEdgeY A v) (allUpperArcs A v) : ℝ) =
              32 * (n : ℝ) ^ 2 * (2 * (curveCrossingNumber v (arcEdgeY A v) (allUpperArcs A v) : ℝ)) := by
            ring
          nlinarith [sq_nonneg (n : ℝ)]
        have h64 : (4 * (n : ℝ) ^ (4 / 3 : ℝ)) ^ 3 = 64 * (n : ℝ) ^ 4 := by
          rw [mul_pow, hrpow_cube]; norm_num
        rw [h64]
        have hn4 : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
        linarith
      by_contra hlt
      push Not at hlt
      have hpos : (0 : ℝ) ≤ 4 * (n : ℝ) ^ (4 / 3 : ℝ) := by positivity
      have : (4 * (n : ℝ) ^ (4 / 3 : ℝ)) ^ 3 < ((allUpperArcs A v).card : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hlt hpos (by norm_num)
      linarith
    · push Not at hdense
      have hE_le : ((allUpperArcs A v).card : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast (le_of_lt hdense)
      linarith
  have hsum_le : ((∑ c : Fin n, (upperSet A v c).card : ℕ) : ℝ) ≤
      ((allUpperArcs A v).card : ℝ) + (n : ℝ) := by
    exact_mod_cast sum_card_upperSet_le A v hv
  linarith

end SortedUpperArcs

end Erdos956Upper

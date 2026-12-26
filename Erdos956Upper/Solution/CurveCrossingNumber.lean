/-
Adapted from Erdos1085/CurveCrossingNumber.lean by Ryan Bethencourt (rbethencourt), Apache-2.0.
https://github.com/rbethencourt/erdos-1085-unit-distances-proof
Revision 4b7cb0ba0856dcfec5817d2fc30ac48b666b3968.
Changes: updated imports and namespace for Erdős 956.
-/
module

public import Solution.XMonotonePlanar
public import Mathlib.Data.Sym.Sym2

/-!
# Continuous `x`-Monotone Curve Crossing Number Inequality (`cr(G) ≥ |E|³ / (64 |V|²)`)

Using `validCurveSweep_edge_le_three_mul` and exact finite binomial subset averaging over
`(Finset.univ : Finset (Fin n)).powerset` (zero `MeasureTheory`), we prove the
Ajtai–Chvátal–Newborn–Szemerédi / Leighton Crossing Number Inequality for proper continuous
`x`-monotone curve drawings whose crossing pairs are vertex-disjoint:
if `|E| ≥ 4 n`, then `|E|³ ≤ 64 n² cr(E)`.
-/

@[expose] public section

namespace Erdos956Upper

open scoped Classical

/-! ### Part 1: Crossing Pairs and Proper Curve Drawings -/

/-- Two directed curves `e₁, e₂ : Fin n × Fin n` cross if they are distinct and meet at an
interior abscissa `x` strictly between both pairs of endpoints. -/
def CurveCrosses {n : ℕ} (v : Fin n → Pt) (edgeY : (Fin n × Fin n) → ℝ → ℝ)
    (e₁ e₂ : Fin n × Fin n) : Prop :=
  e₁ ≠ e₂ ∧ ∃ x : ℝ,
    (v e₁.1).1 < x ∧ x < (v e₁.2).1 ∧
    (v e₂.1).1 < x ∧ x < (v e₂.2).1 ∧
    edgeY e₁ x = edgeY e₂ x

lemma CurveCrosses.symm {n : ℕ} {v : Fin n → Pt} {edgeY : (Fin n × Fin n) → ℝ → ℝ}
    {e₁ e₂ : Fin n × Fin n} (h : CurveCrosses v edgeY e₁ e₂) :
    CurveCrosses v edgeY e₂ e₁ := by
  rcases h with ⟨hne, x, h1l, h1r, h2l, h2r, heq⟩
  exact ⟨hne.symm, x, h2l, h2r, h1l, h1r, heq.symm⟩

/-- A proper continuous `x`-monotone curve drawing on `x`-sorted vertices `v : Fin n → Pt`
in which any two crossing curves are vertex-disjoint. -/
structure ProperCurveDrawing {n : ℕ} (v : Fin n → Pt) (E : Finset (Fin n × Fin n))
    (edgeY : (Fin n × Fin n) → ℝ → ℝ) : Prop where
  lt_of_mem : ∀ e ∈ E, e.1 < e.2
  continuousOn : ∀ e ∈ E, ContinuousOn (edgeY e) (Set.Icc (v e.1).1 (v e.2).1)
  left_eq : ∀ e ∈ E, edgeY e (v e.1).1 = (v e.1).2
  right_eq : ∀ e ∈ E, edgeY e (v e.2).1 = (v e.2).2
  no_vertex_on_open : ∀ e ∈ E, ∀ k : Fin n, e.1 < k → k < e.2 → edgeY e (v k).1 ≠ (v k).2
  cross_disjoint : ∀ e₁ ∈ E, ∀ e₂ ∈ E, CurveCrosses v edgeY e₁ e₂ →
    Disjoint ({e₁.1, e₁.2} : Finset (Fin n)) {e₂.1, e₂.2}

/-- The finite set of unordered crossing curve-pairs in `E`. -/
noncomputable def curveCrossingPairs {n : ℕ} (v : Fin n → Pt)
    (edgeY : (Fin n × Fin n) → ℝ → ℝ) (E : Finset (Fin n × Fin n)) :
    Finset (Sym2 (Fin n × Fin n)) :=
  ((E ×ˢ E).filter fun p => CurveCrosses v edgeY p.1 p.2).image fun p => s(p.1, p.2)

/-- The curve crossing number `cr(E)`: number of unordered pairs of crossing curves. -/
noncomputable def curveCrossingNumber {n : ℕ} (v : Fin n → Pt)
    (edgeY : (Fin n × Fin n) → ℝ → ℝ) (E : Finset (Fin n × Fin n)) : ℕ :=
  (curveCrossingPairs v edgeY E).card

lemma mem_curveCrossingPairs_iff {n : ℕ} {v : Fin n → Pt}
    {edgeY : (Fin n × Fin n) → ℝ → ℝ} {E : Finset (Fin n × Fin n)}
    {c : Sym2 (Fin n × Fin n)} :
    c ∈ curveCrossingPairs v edgeY E ↔
      ∃ e₁ ∈ E, ∃ e₂ ∈ E, CurveCrosses v edgeY e₁ e₂ ∧ s(e₁, e₂) = c := by
  simp only [curveCrossingPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨e₁, e₂⟩, ⟨⟨h1, h2⟩, hcr⟩, rfl⟩
    exact ⟨e₁, h1, e₂, h2, hcr, rfl⟩
  · rintro ⟨e₁, h1, e₂, h2, hcr, rfl⟩
    exact ⟨(e₁, e₂), ⟨⟨h1, h2⟩, hcr⟩, rfl⟩

lemma curveCrossingPairs_mono {n : ℕ} {v : Fin n → Pt}
    {edgeY : (Fin n × Fin n) → ℝ → ℝ} {E₁ E₂ : Finset (Fin n × Fin n)} (h : E₁ ⊆ E₂) :
    curveCrossingPairs v edgeY E₁ ⊆ curveCrossingPairs v edgeY E₂ := by
  intro c hc
  rcases mem_curveCrossingPairs_iff.mp hc with ⟨e₁, h1, e₂, h2, hcr, rfl⟩
  exact mem_curveCrossingPairs_iff.mpr ⟨e₁, h h1, e₂, h h2, hcr, rfl⟩

/-- The 2-element endpoint set of a directed edge `e : Fin n × Fin n`. -/
def edgeEndpoints {n : ℕ} (e : Fin n × Fin n) : Finset (Fin n) := {e.1, e.2}

/-- The union of endpoints of an unordered pair of edges `c : Sym2 (Fin n × Fin n)`. -/
noncomputable def pairVerts {n : ℕ} (c : Sym2 (Fin n × Fin n)) : Finset (Fin n) :=
  Sym2.lift ⟨fun e₁ e₂ => edgeEndpoints e₁ ∪ edgeEndpoints e₂,
    fun _ _ => Finset.union_comm _ _⟩ c

@[simp]
lemma pairVerts_mk {n : ℕ} (e₁ e₂ : Fin n × Fin n) :
    pairVerts s(e₁, e₂) = edgeEndpoints e₁ ∪ edgeEndpoints e₂ := rfl

lemma card_edgeEndpoints_of_lt {n : ℕ} {e : Fin n × Fin n} (hlt : e.1 < e.2) :
    (edgeEndpoints e).card = 2 :=
  Finset.card_pair (ne_of_lt hlt)

lemma card_pairVerts_crossing {n : ℕ} {v : Fin n → Pt}
    {edgeY : (Fin n × Fin n) → ℝ → ℝ} {E : Finset (Fin n × Fin n)}
    (hprop : ProperCurveDrawing v E edgeY) {c : Sym2 (Fin n × Fin n)}
    (hc : c ∈ curveCrossingPairs v edgeY E) :
    (pairVerts c).card = 4 := by
  rcases mem_curveCrossingPairs_iff.mp hc with ⟨e₁, h1, e₂, h2, hcr, rfl⟩
  rw [pairVerts_mk]
  have hdisj : Disjoint (edgeEndpoints e₁) (edgeEndpoints e₂) :=
    hprop.cross_disjoint e₁ h1 e₂ h2 hcr
  rw [Finset.card_union_of_disjoint hdisj,
    card_edgeEndpoints_of_lt (hprop.lt_of_mem e₁ h1),
    card_edgeEndpoints_of_lt (hprop.lt_of_mem e₂ h2)]

/-- Edges of `E` whose both endpoints lie in `S`. -/
def inducedEdges {n : ℕ} (S : Finset (Fin n)) (E : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n) :=
  E.filter fun e => edgeEndpoints e ⊆ S

/-! ### Part 2: Induced Non-Crossing Bound and Linear Crossing Bound -/

/-- Any non-crossing subset `E' ⊆ inducedEdges S E` of a proper curve drawing has
at most `3 * |S|` edges. -/
lemma induced_nonCrossing_card_le {n : ℕ} {v : Fin n → Pt}
    {E : Finset (Fin n × Fin n)} {edgeY : (Fin n × Fin n) → ℝ → ℝ}
    (hv : StrictMono fun i => (v i).1) (hprop : ProperCurveDrawing v E edgeY)
    {S : Finset (Fin n)} {E' : Finset (Fin n × Fin n)}
    (hsub : E' ⊆ inducedEdges S E)
    (hnc : ∀ e₁ ∈ E', ∀ e₂ ∈ E', ¬ CurveCrosses v edgeY e₁ e₂) :
    E'.card ≤ 3 * S.card := by
  let m := S.card
  let emb : Fin m ↪o Fin n := S.orderEmbOfFin rfl
  let v' : Fin m → Pt := fun i => v (emb i)
  have hv' : StrictMono fun i => (v' i).1 := hv.comp emb.strictMono
  let edgeY' : (Fin m × Fin m) → ℝ → ℝ := fun e => edgeY (emb e.1, emb e.2)
  let Esub : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun e => (emb e.1, emb e.2) ∈ E'
  have hmem_emb : ∀ e ∈ E', ∃ i j : Fin m, emb i = e.1 ∧ emb j = e.2 := by
    intro e he
    have hind := Finset.mem_filter.mp (hsub he)
    have h1 : e.1 ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin S rfl]
      exact hind.2 (by simp [edgeEndpoints])
    have h2 : e.2 ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin S rfl]
      exact hind.2 (by simp [edgeEndpoints])
    rcases h1 with ⟨i, hi⟩
    rcases h2 with ⟨j, hj⟩
    exact ⟨i, j, hi, hj⟩
  have hcard : Esub.card = E'.card := by
    let f : Fin m × Fin m → Fin n × Fin n := fun e => (emb e.1, emb e.2)
    have hf_inj : Function.Injective f := by
      intro a b hab
      simp only [f, Prod.mk.injEq] at hab
      exact Prod.ext (emb.injective hab.1) (emb.injective hab.2)
    have himg : Esub.image f = E' := by
      ext e
      simp only [Finset.mem_image, Esub, Finset.mem_filter, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro he
        obtain ⟨i, j, hi, hj⟩ := hmem_emb e he
        refine ⟨(i, j), ?_, Prod.ext hi hj⟩
        rwa [hi, hj]
    rw [← himg, Finset.card_image_of_injective _ hf_inj]
  have hvalid : ValidCurveSweep v' Esub edgeY' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      have he' : (emb e.1, emb e.2) ∈ E' := (Finset.mem_filter.mp he).2
      have heE : (emb e.1, emb e.2) ∈ E := (Finset.mem_filter.mp (hsub he')).1
      exact emb.lt_iff_lt.mp (hprop.lt_of_mem _ heE)
    · intro e he
      have he' : (emb e.1, emb e.2) ∈ E' := (Finset.mem_filter.mp he).2
      have heE : (emb e.1, emb e.2) ∈ E := (Finset.mem_filter.mp (hsub he')).1
      exact hprop.continuousOn (emb e.1, emb e.2) heE
    · intro e he
      have he' : (emb e.1, emb e.2) ∈ E' := (Finset.mem_filter.mp he).2
      have heE : (emb e.1, emb e.2) ∈ E := (Finset.mem_filter.mp (hsub he')).1
      exact hprop.left_eq (emb e.1, emb e.2) heE
    · intro e he
      have he' : (emb e.1, emb e.2) ∈ E' := (Finset.mem_filter.mp he).2
      have heE : (emb e.1, emb e.2) ∈ E := (Finset.mem_filter.mp (hsub he')).1
      exact hprop.right_eq (emb e.1, emb e.2) heE
    · intro e he k hk1 hk2
      have he' : (emb e.1, emb e.2) ∈ E' := (Finset.mem_filter.mp he).2
      have heE : (emb e.1, emb e.2) ∈ E := (Finset.mem_filter.mp (hsub he')).1
      exact hprop.no_vertex_on_open (emb e.1, emb e.2) heE (emb k)
        (emb.strictMono hk1) (emb.strictMono hk2)
    · intro e₁ he₁ e₂ he₂ hne x h1l h1r h2l h2r heq
      have he₁' : (emb e₁.1, emb e₁.2) ∈ E' := (Finset.mem_filter.mp he₁).2
      have he₂' : (emb e₂.1, emb e₂.2) ∈ E' := (Finset.mem_filter.mp he₂).2
      have hne' : (emb e₁.1, emb e₁.2) ≠ (emb e₂.1, emb e₂.2) := by
        intro h
        simp only [Prod.mk.injEq] at h
        exact hne (Prod.ext (emb.injective h.1) (emb.injective h.2))
      exact hnc _ he₁' _ he₂' ⟨hne', x, h1l, h1r, h2l, h2r, heq⟩
  have hle := validCurveSweep_edge_le_three_mul hv' hvalid
  omega

/-- **Linear Crossing Bound on Induced Subgraphs**: For any `S ⊆ Fin n` and `E' ⊆ inducedEdges S E`,
`|E'| ≤ 3 * |S| + cr(E')`. -/
lemma induced_card_le_three_mul_add_crossing {n : ℕ} {v : Fin n → Pt}
    {E : Finset (Fin n × Fin n)} {edgeY : (Fin n × Fin n) → ℝ → ℝ}
    (hv : StrictMono fun i => (v i).1) (hprop : ProperCurveDrawing v E edgeY)
    {S : Finset (Fin n)} {E' : Finset (Fin n × Fin n)} (hsub : E' ⊆ inducedEdges S E) :
    E'.card ≤ 3 * S.card + curveCrossingNumber v edgeY E' := by
  suffices h : ∀ k : ℕ, ∀ F : Finset (Fin n × Fin n), F.card = k →
      F ⊆ inducedEdges S E → F.card ≤ 3 * S.card + curveCrossingNumber v edgeY F from
    h E'.card E' rfl hsub
  intro k
  induction k with
  | zero =>
    intro F hcard _
    omega
  | succ k ih =>
    intro F hcard hFsub
    by_cases hnc : ∀ e₁ ∈ F, ∀ e₂ ∈ F, ¬ CurveCrosses v edgeY e₁ e₂
    · have hle := induced_nonCrossing_card_le hv hprop hFsub hnc
      omega
    · push Not at hnc
      rcases hnc with ⟨e₁, he₁, e₂, he₂, hcr⟩
      let F' := F.erase e₁
      have hsubF : F' ⊆ F := Finset.erase_subset e₁ F
      have hcard' : F'.card = k := by
        have h1 : F'.card = F.card - 1 := Finset.card_erase_of_mem he₁
        omega
      have hih := ih F' hcard' (hsubF.trans hFsub)
      have hmem : s(e₁, e₂) ∈ curveCrossingPairs v edgeY F :=
        mem_curveCrossingPairs_iff.mpr ⟨e₁, he₁, e₂, he₂, hcr, rfl⟩
      have hnotmem : s(e₁, e₂) ∉ curveCrossingPairs v edgeY F' := by
        intro hmem'
        rcases mem_curveCrossingPairs_iff.mp hmem' with ⟨f₁, hf₁, f₂, hf₂, _, hfeq⟩
        rcases Sym2.eq_iff.mp hfeq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact (Finset.mem_erase.mp hf₁).1 rfl
        · exact (Finset.mem_erase.mp hf₂).1 rfl
      have hcr_lt : curveCrossingNumber v edgeY F' < curveCrossingNumber v edgeY F := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨curveCrossingPairs_mono hsubF, fun heq => hnotmem (heq ▸ hmem)⟩
      omega

/-! ### Part 3: Exact Finite Binomial Subset Averaging -/

lemma sum_powerset_binom_weight {α : Type*} [DecidableEq α] (U : Finset α) (p : ℝ) :
    ∑ T ∈ U.powerset, p ^ T.card * (1 - p) ^ (U.card - T.card) = 1 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint U.powerset (U.powerset.image (insert x)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact hx (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self x T))
    rw [Finset.sum_union hdisj, Finset.card_insert_of_notMem hx]
    have h1 : ∑ T ∈ U.powerset, p ^ T.card * (1 - p) ^ (U.card + 1 - T.card) =
        (1 - p) * ∑ T ∈ U.powerset, p ^ T.card * (1 - p) ^ (U.card - T.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hle : T.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
      have hsub : U.card + 1 - T.card = (U.card - T.card) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have hinj : Set.InjOn (insert x) (U.powerset : Set (Finset α)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have hx1 : x ∉ T₁ := fun h => hx (Finset.mem_powerset.mp hT₁ h)
      have hx2 : x ∉ T₂ := fun h => hx (Finset.mem_powerset.mp hT₂ h)
      have := congrArg (fun S => S.erase x) heq
      simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this
    have h2 : ∑ S ∈ U.powerset.image (insert x), p ^ S.card * (1 - p) ^ (U.card + 1 - S.card) =
        p * ∑ T ∈ U.powerset, p ^ T.card * (1 - p) ^ (U.card - T.card) := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hxT : x ∉ T := fun h => hx (Finset.mem_powerset.mp hT h)
      rw [Finset.card_insert_of_notMem hxT, Nat.add_sub_add_right, pow_succ]
      ring
    rw [h1, h2, ih]
    ring

lemma sum_powerset_weight_superset {α : Type*} [DecidableEq α] {V A : Finset α}
    (hAV : A ⊆ V) (p : ℝ) :
    ∑ S ∈ V.powerset.filter (fun S => A ⊆ S),
        p ^ S.card * (1 - p) ^ (V.card - S.card) = p ^ A.card := by
  have himg : (V \ A).powerset.image (fun T => A ∪ T) = V.powerset.filter (fun S => A ⊆ S) := by
    ext S
    simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_filter]
    constructor
    · rintro ⟨T, hT, rfl⟩
      refine ⟨Finset.union_subset hAV (hT.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · rintro ⟨hSV, hAS⟩
      refine ⟨S \ A, Finset.sdiff_subset_sdiff hSV (le_refl A), Finset.union_sdiff_of_subset hAS⟩
  have hinj : Set.InjOn (fun T => A ∪ T) ((V \ A).powerset : Set (Finset α)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    have hd1 : Disjoint A T₁ := disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hT₁)
    have hd2 : Disjoint A T₂ := disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hT₂)
    have := congrArg (fun S => S \ A) heq
    simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
  rw [← himg, Finset.sum_image hinj]
  have hcard_sdiff : (V \ A).card = V.card - A.card := Finset.card_sdiff_of_subset hAV
  calc ∑ T ∈ (V \ A).powerset,
          p ^ (A ∪ T).card * (1 - p) ^ (V.card - (A ∪ T).card)
      = ∑ T ∈ (V \ A).powerset,
          p ^ A.card * (p ^ T.card * (1 - p) ^ ((V \ A).card - T.card)) := by
        refine Finset.sum_congr rfl fun T hT => ?_
        have hdisj : Disjoint A T :=
          disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hT)
        rw [Finset.card_union_of_disjoint hdisj, pow_add, hcard_sdiff, Nat.sub_add_eq]
        ring
    _ = p ^ A.card * ∑ T ∈ (V \ A).powerset, p ^ T.card * (1 - p) ^ ((V \ A).card - T.card) := by
        rw [Finset.mul_sum]
    _ = p ^ A.card := by
        rw [sum_powerset_binom_weight, mul_one]

/-! ### Part 4: Curve Crossing Number Inequality -/

lemma curveCrossingPairs_induced_eq {n : ℕ} {v : Fin n → Pt}
    {edgeY : (Fin n × Fin n) → ℝ → ℝ} {S : Finset (Fin n)} {E : Finset (Fin n × Fin n)} :
    curveCrossingPairs v edgeY (inducedEdges S E) =
      (curveCrossingPairs v edgeY E).filter (fun c => pairVerts c ⊆ S) := by
  ext c
  simp only [Finset.mem_filter, mem_curveCrossingPairs_iff, inducedEdges]
  constructor
  · rintro ⟨e₁, ⟨h1, h1S⟩, e₂, ⟨h2, h2S⟩, hcr, rfl⟩
    exact ⟨⟨e₁, h1, e₂, h2, hcr, rfl⟩, Finset.union_subset h1S h2S⟩
  · rintro ⟨⟨e₁, h1, e₂, h2, hcr, rfl⟩, hsub⟩
    rw [pairVerts_mk, Finset.union_subset_iff] at hsub
    exact ⟨e₁, ⟨h1, hsub.1⟩, e₂, ⟨h2, hsub.2⟩, hcr, rfl⟩

/-- Parametric probabilistic bound for proper `x`-monotone curve drawings:
for `p ∈ [0, 1]`, `p² |E| ≤ 3 p n + p⁴ cr(E)`. -/
theorem curveCrossing_prob_bound {n : ℕ} {v : Fin n → Pt}
    {E : Finset (Fin n × Fin n)} {edgeY : (Fin n × Fin n) → ℝ → ℝ}
    (hv : StrictMono fun i => (v i).1) (hprop : ProperCurveDrawing v E edgeY)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ 2 * (E.card : ℝ) ≤ 3 * p * (n : ℝ) + p ^ 4 * (curveCrossingNumber v edgeY E : ℝ) := by
  let V : Finset (Fin n) := Finset.univ
  have hVcard : V.card = n := Finset.card_fin n
  let w : Finset (Fin n) → ℝ := fun S => p ^ S.card * (1 - p) ^ (V.card - S.card)
  have hw_nonneg : ∀ S ∈ V.powerset, 0 ≤ w S := fun S _ =>
    mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  have hpointwise : ∀ S ∈ V.powerset,
      w S * ((inducedEdges S E).card : ℝ) ≤
        3 * (w S * (S.card : ℝ)) +
          w S * (curveCrossingNumber v edgeY (inducedEdges S E) : ℝ) := by
    intro S hS
    have hlin := induced_card_le_three_mul_add_crossing hv hprop (S := S) (le_refl _)
    have hlinR : ((inducedEdges S E).card : ℝ) ≤
        3 * (S.card : ℝ) + (curveCrossingNumber v edgeY (inducedEdges S E) : ℝ) := by
      exact_mod_cast hlin
    nlinarith [hw_nonneg S hS]
  have hsum := Finset.sum_le_sum hpointwise
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hE_exp : ∑ S ∈ V.powerset, w S * ((inducedEdges S E).card : ℝ) = p ^ 2 * (E.card : ℝ) := by
    calc ∑ S ∈ V.powerset, w S * ((inducedEdges S E).card : ℝ)
        = ∑ S ∈ V.powerset, ∑ e ∈ E, if edgeEndpoints e ⊆ S then w S else 0 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          rfl
      _ = ∑ e ∈ E, ∑ S ∈ V.powerset, if edgeEndpoints e ⊆ S then w S else 0 := Finset.sum_comm
      _ = ∑ e ∈ E, p ^ 2 := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [← Finset.sum_filter]
          rw [sum_powerset_weight_superset (Finset.subset_univ _) p,
            card_edgeEndpoints_of_lt (hprop.lt_of_mem e he)]
      _ = p ^ 2 * (E.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hV_exp : ∑ S ∈ V.powerset, w S * (S.card : ℝ) = p * (n : ℝ) := by
    calc ∑ S ∈ V.powerset, w S * (S.card : ℝ)
        = ∑ S ∈ V.powerset, ∑ u ∈ V, if ({u} : Finset (Fin n)) ⊆ S then w S else 0 := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hfilter : V.filter (fun u => ({u} : Finset (Fin n)) ⊆ S) = S := by
            ext u
            simp only [Finset.mem_filter, Finset.singleton_subset_iff]
            exact ⟨fun h => h.2, fun hu => ⟨Finset.mem_univ u, hu⟩⟩
          rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ u ∈ V, ∑ S ∈ V.powerset, if ({u} : Finset (Fin n)) ⊆ S then w S else 0 :=
          Finset.sum_comm
      _ = ∑ u ∈ V, p := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter]
          rw [sum_powerset_weight_superset (Finset.subset_univ _) p, Finset.card_singleton, pow_one]
      _ = p * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm, hVcard]
  have hC_exp : ∑ S ∈ V.powerset, w S * (curveCrossingNumber v edgeY (inducedEdges S E) : ℝ) =
      p ^ 4 * (curveCrossingNumber v edgeY E : ℝ) := by
    calc ∑ S ∈ V.powerset, w S * (curveCrossingNumber v edgeY (inducedEdges S E) : ℝ)
        = ∑ S ∈ V.powerset, ∑ c ∈ curveCrossingPairs v edgeY E,
            if pairVerts c ⊆ S then w S else 0 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.sum_filter, ← curveCrossingPairs_induced_eq, Finset.sum_const, nsmul_eq_mul,
            mul_comm]
          rfl
      _ = ∑ c ∈ curveCrossingPairs v edgeY E, ∑ S ∈ V.powerset,
            if pairVerts c ⊆ S then w S else 0 := Finset.sum_comm
      _ = ∑ c ∈ curveCrossingPairs v edgeY E, p ^ 4 := by
          refine Finset.sum_congr rfl fun c hc => ?_
          rw [← Finset.sum_filter]
          rw [sum_powerset_weight_superset (Finset.subset_univ _) p,
            card_pairVerts_crossing hprop hc]
      _ = p ^ 4 * (curveCrossingNumber v edgeY E : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  rw [hE_exp, hV_exp, hC_exp] at hsum
  linarith

/-- **Continuous `x`-Monotone Curve Crossing Number Inequality**:
If `4 * n ≤ |E|`, then `|E|³ ≤ 64 * n² * cr(E)`. -/
theorem curveCrossing_number_ineq_mul {n : ℕ} {v : Fin n → Pt}
    {E : Finset (Fin n × Fin n)} {edgeY : (Fin n × Fin n) → ℝ → ℝ}
    (hv : StrictMono fun i => (v i).1) (hprop : ProperCurveDrawing v E edgeY)
    (hdense : 4 * n ≤ E.card) :
    (E.card : ℝ) ^ 3 ≤ 64 * (n : ℝ) ^ 2 * (curveCrossingNumber v edgeY E : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hE0 : E.card = 0 := by
      rw [Finset.card_eq_zero]
      ext e
      exact Fin.elim0 e.1
    simp [hE0]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hEge : 4 * (n : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hdense
    have hEpos : (0 : ℝ) < (E.card : ℝ) := by linarith
    let p : ℝ := 4 * (n : ℝ) / (E.card : ℝ)
    have hp0 : 0 ≤ p := div_nonneg (by positivity) (le_of_lt hEpos)
    have hp1 : p ≤ 1 := (div_le_one hEpos).mpr hEge
    have hbound := curveCrossing_prob_bound hv hprop hp0 hp1
    have hE4_pos : (0 : ℝ) < (E.card : ℝ) ^ 4 := pow_pos hEpos 4
    have hmul : (E.card : ℝ) ^ 4 * (p ^ 2 * (E.card : ℝ)) ≤
        (E.card : ℝ) ^ 4 * (3 * p * (n : ℝ) + p ^ 4 * (curveCrossingNumber v edgeY E : ℝ)) :=
      mul_le_mul_of_nonneg_left hbound (le_of_lt hE4_pos)
    have hEne : (E.card : ℝ) ≠ 0 := ne_of_gt hEpos
    have hsimp1 : (E.card : ℝ) ^ 4 * (p ^ 2 * (E.card : ℝ)) =
        16 * (n : ℝ) ^ 2 * (E.card : ℝ) ^ 3 := by
      dsimp only [p]; field_simp [hEne]; ring
    have hsimp2 : (E.card : ℝ) ^ 4 *
        (3 * p * (n : ℝ) + p ^ 4 * (curveCrossingNumber v edgeY E : ℝ)) =
        12 * (n : ℝ) ^ 2 * (E.card : ℝ) ^ 3 +
        256 * (n : ℝ) ^ 4 * (curveCrossingNumber v edgeY E : ℝ) := by
      dsimp only [p]; field_simp [hEne]; ring
    rw [hsimp1, hsimp2] at hmul
    have hn2_pos : (0 : ℝ) < 4 * (n : ℝ) ^ 2 := by positivity
    nlinarith

end Erdos956Upper

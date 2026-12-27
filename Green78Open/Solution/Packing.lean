module

public import Solution.Volume

/-!
# Two classes of points on an annulus

The volume estimates force an almost diametrical pair in every relevant ball.
Balls around that pair and a smaller central ball leave too little measure
for a fourth disjoint ball. This separates a thin annulus into two classes
with quantitative distance bounds.
-/

@[expose] public section

open MeasureTheory Pointwise Topology Filter Set

namespace Green78Compact

variable {G : Type*} [Group G]

/-- Local geometry of the left-invariant distance from translated overlaps. -/
structure Length (G : Type*) [Group G] where
  L : G → ℝ
  one : L 1 = 0
  inv (x : G) : L x⁻¹ = L x
  mul (x y : G) : L (x * y) ≤ L x + L y

namespace Length

variable (d : Length G)

def D (x y : G) := d.L (x⁻¹ * y)

theorem symm (x y : G) : d.D x y = d.D y x := by
  unfold D
  rw [← d.inv (x⁻¹ * y), mul_inv_rev, inv_inv]

theorem tri (x y z : G) : d.D x z ≤ d.D x y + d.D y z := by
  unfold D
  simpa only [mul_assoc, mul_inv_cancel_left] using d.mul (x⁻¹ * y) (y⁻¹ * z)

theorem one_D (x : G) : d.D 1 x = d.L x := by simp [D]

def ball (r : ℝ) := {x | d.L x ≤ r}

def around (x : G) (r : ℝ) := {y | d.D x y ≤ r}

theorem around_eq (x : G) (r : ℝ) : d.around x r = x • d.ball r := by
  ext y
  simp [around, ball, D, mem_smul_set_iff_inv_smul_mem]

theorem disjoint {x y : G} {a b : ℝ} (h : a + b < d.D x y) :
    Disjoint (d.around x a) (d.around y b) := by
  refine disjoint_left.mpr fun z hx hy => ?_
  change d.D x z ≤ a at hx
  change d.D y z ≤ b at hy
  linarith [d.tri x z y, d.symm y z]

theorem around_sub {x : G} {a b : ℝ} (h : d.L x + a ≤ b) : d.around x a ⊆ d.ball b := by
  intro z hz
  change d.D x z ≤ a at hz
  change d.L z ≤ b
  have e := d.tri 1 x z
  rw [d.one_D, d.one_D] at e
  linarith

variable [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [IsTopologicalGroup G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- Scale is one tenth the measure of the original set. -/
structure Profile (d : Length G) (μ : Measure G) (t : ℝ) : Prop where
  pos : 0 < t
  small : t < 1 / 100
  cont : Continuous d.L
  lower : ∀ r : ℝ, r ≤ 5 * t → 2 * r - t / 100000 ≤ μ.real (d.ball r)
  upper : ∀ r : ℝ, 0 ≤ r → r ≤ 5 * t → μ.real (d.ball r) ≤ 2 * r + t / 1000

variable {d μ} {t : ℝ}

omit [T2Space G] [SecondCountableTopology G] [IsProbabilityMeasure μ] in
lemma Profile.lower_around (h : d.Profile μ t) (x : G) {r : ℝ} (hr : r ≤ 5 * t) :
    2 * r - t / 100000 ≤ μ.real (d.around x r) := by
  rw [d.around_eq, real_smul]
  exact h.lower r hr

variable [CompactSpace G] [ConnectedSpace G]

/-- A difference set supplies two almost antipodal points of a prescribed ball. -/
lemma Profile.diameter (h : d.Profile μ t) {r : ℝ} (hr : t / 2 ≤ r) (hr' : r ≤ 2 * t) :
    ∃ x y, d.L x ≤ r ∧ d.L y ≤ r ∧ 2 * r - t / 1000 < d.D x y := by
  have hp := h.pos
  have hs := h.small
  have hK : IsCompact (d.ball r) := (isClosed_le h.cont continuous_const).isCompact
  have hl := h.lower r (by linarith)
  have hu := h.upper (2 * r - t / 1000) (by linarith) (by linarith)
  by_contra! hn
  have hsub : (d.ball r)⁻¹ * d.ball r ⊆ d.ball (2 * r - t / 1000) := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
    have key := hn a⁻¹ b (Set.mem_inv.mp ha) hb
    unfold D at key
    rw [inv_inv] at key
    exact key
  have ha : 0 < μ.real (d.ball r) := by linarith
  have hm := measureReal_mono (μ := μ) hsub
  have he := kemperman_inv μ hK hK ha ha (by linarith)
  linarith

/-- On a thin annulus there are two directions. Points carrying the same sign are
close. Oppositely signed points are far apart. -/
structure Split (d : Length G) (a b e : ℝ) where
  side : G → Prop
  same : ∀ x y, d.L x ∈ Icc a b → d.L y ∈ Icc a b →
    (side x ↔ side y) → d.D x y ≤ b - a + e
  diff : ∀ x y, d.L x ∈ Icc a b → d.L y ∈ Icc a b →
    ¬(side x ↔ side y) → 2 * a - e ≤ d.D x y

lemma Profile.split (h : d.Profile μ t) {a b : ℝ} (ha : t / 2 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2 * t) : Nonempty (d.Split a b (t / 20)) := by
  have hp := h.pos
  let r := (a + b) / 2
  let u := (b - a) / 2 + t / 100
  let v := a - t / 100 - t / 500
  let w := t / 200
  have hr : r = (a + b) / 2 := rfl
  have hu : u = (b - a) / 2 + t / 100 := rfl
  have hv : v = a - t / 100 - t / 500 := rfl
  have hw : w = t / 200 := rfl
  obtain ⟨x,y,hx,hy,hxy⟩ := h.diameter (show t / 2 ≤ r by linarith) (by linarith)
  have hsum := d.tri x 1 y
  rw [d.symm x 1, d.one_D, d.one_D] at hsum
  have cover (z : G) (hz : d.L z ∈ Icc a b) :
      d.D x z ≤ u + w ∨ d.D y z ≤ u + w := by
    obtain ⟨hz1,hz2⟩ := hz
    by_contra! hn
    let E := d.around 1 v
    let X := d.around x u
    let Y := d.around y u
    let Z := d.around z w
    have eX : Disjoint E X := d.disjoint (by rw [d.one_D]; linarith)
    have eY : Disjoint E Y := d.disjoint (by rw [d.one_D]; linarith)
    have eZ : Disjoint E Z := d.disjoint (by rw [d.one_D]; linarith)
    have xY : Disjoint X Y := d.disjoint (by linarith)
    have xZ : Disjoint X Z := d.disjoint hn.1
    have yZ : Disjoint Y Z := d.disjoint hn.2
    have hsub : ((E ∪ X) ∪ Y) ∪ Z ⊆ d.ball (r + u) :=
      union_subset (union_subset (union_subset
        (d.around_sub (by rw [d.one]; linarith)) (d.around_sub (by linarith)))
        (d.around_sub (by linarith))) (d.around_sub (by linarith))
    have hμ := (measureReal_mono (μ := μ) hsub).trans
      (h.upper _ (by linarith) (by linarith))
    have meas (g : G) (s : ℝ) : MeasurableSet (d.around g s) :=
      (isClosed_le (h.cont.comp (continuous_const.mul continuous_id))
        continuous_const).measurableSet
    rw [measureReal_union (disjoint_union_left.mpr
        ⟨disjoint_union_left.mpr ⟨eZ,xZ⟩,yZ⟩) (meas _ _),
      measureReal_union (disjoint_union_left.mpr ⟨eY,xY⟩) (meas _ _),
      measureReal_union eX (meas _ _)] at hμ
    unfold E X Y Z at hμ
    linarith [h.lower_around 1 (show v ≤ 5*t by linarith),
      h.lower_around x (show u ≤ 5*t by linarith),
      h.lower_around y (show u ≤ 5*t by linarith),
      h.lower_around z (show w ≤ 5*t by linarith)]
  let P := fun z => d.D x z ≤ u + w
  have hd (z z' : G) (hz : P z) (hz' : ¬P z') (ha' : d.L z' ∈ Icc a b) :
      2 * a - t / 20 ≤ d.D z z' := by
    have h' := (cover z' ha').resolve_left hz'
    unfold P at hz
    linarith [d.tri x z y, d.tri z z' y, d.symm y z']
  refine ⟨⟨P,?_,?_⟩⟩
  · intro z z' hz hz' he
    by_cases hP : P z
    · have hP' := he.mp hP
      unfold P at hP hP'
      linarith [d.tri z x z', d.symm x z]
    · have k := (cover z hz).resolve_left hP
      have k' := (cover z' hz').resolve_left (mt he.mpr hP)
      linarith [d.tri z y z', d.symm y z]
  · intro z z' hz hz' he
    by_cases hP : P z
    · exact hd z z' hP (fun h' => he (iff_of_true hP h')) hz'
    · rw [d.symm]
      exact hd z' z (by by_contra h'; exact he (iff_of_false hP h')) hP hz

end Length
end Green78Compact

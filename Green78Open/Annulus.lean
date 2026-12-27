module

public import Solution

/-!
# Triangles and four equally spaced rotations

For the overlap distance in Jing and Tran, the volume of a ball is nearly
linear when doubling is close to two. We use Kemperman's inequality on the
difference set of a union of disjoint balls. A triangle with unequal radii
rules out intermediate distances on a sphere. A second test on four points
of a circle rules out a short return at twice the first hitting time.
-/

@[expose] public section

open MeasureTheory Pointwise Topology Filter Set

namespace Green78Compact.Length

variable {G : Type*} [Group G] (d : Length G)

lemma dist_inside {x y a b : G} {r s R : ℝ} (ha : a ∈ d.around x r)
    (hb : b ∈ d.around y s) (h : r + d.D x y + s ≤ R) : d.D a b ≤ R := by
  change d.D x a ≤ r at ha
  change d.D y b ≤ s at hb
  linarith [d.symm x a, d.tri a x b, d.tri x y b]

lemma dist_self (x : G) : d.D x x = 0 := by rw [D, inv_mul_cancel, d.one]

variable [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [IsTopologicalGroup G] [CompactSpace G] [ConnectedSpace G]
  {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

structure Bounds (d : Length G) (μ : Measure G) (t : ℝ) : Prop where
  pos : 0 < t
  small : t < 1 / 1000
  cont : Continuous d.L
  lower : ∀ r : ℝ, r ≤ 320 * t → 2 * r - 41 * t / 10 ≤ μ.real (d.ball r)
  upper : ∀ r : ℝ, 0 ≤ r → r ≤ 220 * t → μ.real (d.ball r) ≤ 2 * r + 14 * t

variable {d} {t : ℝ}

omit [SecondCountableTopology G] [ConnectedSpace G] [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [T2Space G] [BorelSpace G] in
lemma Bounds.compact (h : d.Bounds μ t) (x : G) (r : ℝ) : IsCompact (d.around x r) :=
  (isClosed_le (h.cont.comp (continuous_const.mul continuous_id)) continuous_const).isCompact

omit [T2Space G] [SecondCountableTopology G] [IsProbabilityMeasure μ]
  [ConnectedSpace G] [CompactSpace G] in
lemma Bounds.lower_around (h : d.Bounds μ t) (x : G) {r : ℝ} (hr : r ≤ 320 * t) :
    2 * r - 41 * t / 10 ≤ μ.real (d.around x r) := by
  rw [d.around_eq, real_smul]
  exact h.lower r hr

omit [CompactSpace G] in
lemma Bounds.packing (h : d.Bounds μ t) {R : ℝ} (hp : 0 ≤ R) (hr : R ≤ 220 * t)
    {S : Set G} (hs : IsCompact S) (hd : ∀ a ∈ S, ∀ b ∈ S, d.D a b ≤ R) :
    μ.real S ≤ R + 7 * t := by
  have ht := h.pos
  have hsub : S⁻¹ * S ⊆ d.ball R := by
    rintro z ⟨a, ha, b, hb, rfl⟩
    have e := hd _ (mem_inv.mp ha) _ hb
    rw [D, inv_inv] at e
    exact e
  have hu := (measureReal_mono (μ := μ) hsub).trans (h.upper R hp hr)
  by_cases hh : 0 < μ.real S
  · have hk := kemperman_inv μ hs hs hh hh (by linarith [h.small])
    linarith
  · linarith

/-- The three radii are chosen so each pair sums to just under its separation. -/
lemma Bounds.dichotomy (h : d.Bounds μ t) {x y : G}
    (hx : d.L x = 100*t) (hy : d.L y = 100*t) :
    d.D x y < 22*t ∨ 110*t < d.D x y := by
  by_contra! hn
  obtain ⟨hl, hu⟩ := hn
  have ht := h.pos
  let u := 100*t - d.D x y / 2 - t/4
  let v := d.D x y / 2 - t/4
  let R := max (200*t) (2*d.D x y)
  have hu' : u = 100*t - d.D x y / 2 - t/4 := rfl
  have hv' : v = d.D x y / 2 - t/4 := rfl
  have h₀ : 200*t ≤ R := le_max_left _ _
  have h₁ : 2*d.D x y ≤ R := le_max_right _ _
  have h₂ : R ≤ 220*t := max_le (by linarith) (by linarith)
  have ex : d.D 1 x = 100*t := (d.one_D x).trans hx
  have ey : d.D 1 y = 100*t := (d.one_D y).trans hy
  have hpun := h.packing (R := R) (by linarith) h₂
    (((h.compact 1 u).union (h.compact x v)).union (h.compact y v)) (by
      rintro a ((ha|ha)|ha) b ((hb|hb)|hb) <;>
        apply d.dist_inside ha hb <;>
        linarith [d.dist_self 1, d.dist_self x, d.dist_self y, d.symm x 1, d.symm y 1, d.symm y x])
  rw [measureReal_union (disjoint_union_left.mpr
      ⟨d.disjoint (by linarith), d.disjoint (by linarith)⟩) (h.compact _ _).measurableSet,
    measureReal_union (d.disjoint (by linarith)) (h.compact _ _).measurableSet] at hpun
  have he := h.lower_around 1 (show u ≤ 320*t by linarith)
  have ha := h.lower_around x (show v ≤ 320*t by linarith)
  have hb := h.lower_around y (show v ≤ 320*t by linarith)
  unfold R at hpun
  rcases le_total (200*t) (2*d.D x y) with hle|hle
  · rw [max_eq_right hle] at hpun
    linarith
  · rw [max_eq_left hle] at hpun
    linarith

/-- Radii at the identity, the two half-turn times and the full time.
It is useful to give the two middle points larger balls if they are far
from the identity. -/
lemma Bounds.no_four (h : d.Bounds μ t) {a b c : G} {r s u R : ℝ}
    (hr : r ≤ 320*t) (hs : s ≤ 320*t) (hu : u ≤ 320*t)
    (hp : 0 ≤ R) (hR : R ≤ 220*t) (hsum : R + 24*t < 2*(r + 2*s + u))
    (ha : d.L a ∈ Ioc (r+s) (R-r-s)) (hb : d.L b ∈ Ioc (r+s) (R-r-s))
    (hc : d.L c ∈ Ioc (r+u) (R-r-u))
    (hab : d.D a b ∈ Ioc (s+s) (R-s-s)) (hac : d.D a c ∈ Ioc (s+u) (R-s-u))
    (hbc : d.D b c ∈ Ioc (s+u) (R-s-u)) : False := by
  have ht := h.pos
  rw [← d.one_D a] at ha
  rw [← d.one_D b] at hb
  rw [← d.one_D c] at hc
  obtain ⟨ha, ha'⟩ := ha
  obtain ⟨hb, hb'⟩ := hb
  obtain ⟨hc, hc'⟩ := hc
  obtain ⟨hab, hab'⟩ := hab
  obtain ⟨hac, hac'⟩ := hac
  obtain ⟨hbc, hbc'⟩ := hbc
  have hpun := h.packing hp hR
    ((((h.compact 1 r).union (h.compact a s)).union (h.compact b s)).union (h.compact c u))
    (by
      rintro x (((hx|hx)|hx)|hx) y (((hy|hy)|hy)|hy) <;>
        apply d.dist_inside hx hy <;>
        linarith [d.dist_self 1, d.dist_self a, d.dist_self b, d.dist_self c,
          d.symm a 1, d.symm b 1, d.symm c 1, d.symm b a, d.symm c a, d.symm c b])
  rw [measureReal_union (disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨d.disjoint hc, d.disjoint hac⟩, d.disjoint hbc⟩)
      (h.compact _ _).measurableSet,
    measureReal_union (disjoint_union_left.mpr ⟨d.disjoint hb, d.disjoint hab⟩)
      (h.compact _ _).measurableSet,
    measureReal_union (d.disjoint ha) (h.compact _ _).measurableSet] at hpun
  linarith [h.lower_around 1 hr, h.lower_around a hs, h.lower_around b hs,
    h.lower_around c hu]

variable {p : Sweep G} {g : G} {u : ℝ}

/-- The first exit and its inverse cannot be close. Otherwise the four times
−u/2, 0, u/2, u contradict the diameter estimate. -/
lemma Bounds.opposite (h : d.Bounds μ t) (hu : First p d (100*t) g u) :
    110*t < d.D (p.p g (-u)) (p.p g u) := by
  have ht := h.pos
  obtain ⟨hu0, he, hle⟩ := hu
  have neg (v : ℝ) : d.L (p.p g (-v)) = d.L (p.p g v) := by
    rw [← zero_sub, ← p.sub, p.zero, mul_one, d.inv]
  rcases h.dichotomy ((neg u).trans he) he with hs|hs
  · let a := p.p g (-(u/2))
    let b := p.p g (u/2)
    let c := p.p g u
    have hab : d.D a b = 100*t := by
      unfold a b
      rw [along, show u/2 - -(u/2) = u by ring, he]
    have ha : d.L a = d.L b := neg _
    have hh : d.L b ≤ 100*t := hle _ ⟨by linarith, by linarith⟩
    have hbc : d.D b c = d.L b := by
      unfold b c
      rw [along, show u-u/2 = u/2 by ring]
    have hpa : d.D a (p.p g (-u)) = d.L b := by
      unfold a b
      rw [along, show -u - -(u/2) = -(u/2) by ring, neg]
    have hlo := d.tri a 1 b
    rw [d.symm a 1, d.one_D, d.one_D] at hlo
    have hhi := d.tri a (p.p g (-u)) c
    change d.D (p.p g (-u)) c < 22*t at hs
    have hlo' := d.tri a c b
    rw [d.symm c b] at hlo'
    change d.L c = 100*t at he
    have hmid := d.tri a c (p.p g (-u))
    rw [d.symm c (p.p g (-u))] at hmid
    exfalso
    by_cases hsmall : d.L b ≤ 61*t
    · apply h.no_four (a := a) (b := b) (c := c)
        (r := 27*t) (s := 22*t) (u := 16*t) (R := 144*t) <;> (try constructor) <;> linarith
    · apply h.no_four (a := a) (b := b) (c := c)
        (r := 29*t) (s := 30*t) (u := 8*t) (R := 160*t) <;> (try constructor) <;> linarith
  · exact hs

/-- Every direction reaches the radius if at least one element reaches
three times that radius. The additional room at double time gives openness. -/
lemma Bounds.all_hit (h : d.Bounds μ t) (p : Sweep G) (hbig : ∃ x, 300*t < d.L x)
    (g : G) : ∃ u, First p d (100*t) g u := by
  have ht := h.pos
  let S := {x | ∃ u : ℝ, 0 ≤ u ∧ 100*t ≤ d.L (p.p x u)}
  have hop : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨v,hv,he⟩
    obtain ⟨u,_,hu⟩ := first_hit h.cont (by linarith : 0 < 100*t) hv he
    have hd := h.opposite hu
    rw [along] at hd
    have h₀ := hu.1
    have hc : Continuous fun y => d.L (p.p y (u - -u)) :=
      h.cont.comp (p.cont.comp (continuous_id.prodMk continuous_const))
    have hh : ∀ᶠ y in 𝓝 x, 100*t < d.L (p.p y (u - -u)) :=
      continuousAt_const.eventually_lt hc.continuousAt (by linarith)
    exact hh.mono fun y hy => ⟨_, by linarith, hy.le⟩
  have hcl : IsClosed S := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hh : ∀ s ∈ Icc 0 p.period, d.L (p.p x s) < 100*t := by
      intro s hs
      exact lt_of_not_ge fun h' => hx ⟨s,hs.1,h'⟩
    have he := short_uniform (g := x) (f := fun q => d.L (p.p q.1 q.2))
      (h.cont.comp p.cont) hh
    refine he.mono fun y hy h' => ?_
    obtain ⟨s,_,hs⟩ := h'
    obtain ⟨v,hv,ev⟩ := p.reduce y s
    rw [ev] at hs
    exact (hy v hv).not_ge hs
  have hne : S.Nonempty := by
    by_contra hn
    have hs (g : G) (s : ℝ) : d.L (p.p g s) < 100*t := by
      obtain ⟨v,hv,ev⟩ := p.reduce g s
      rw [ev]
      exact lt_of_not_ge fun h' => hn ⟨g,v,hv.1,h'⟩
    obtain ⟨x,hx⟩ := hbig
    obtain ⟨i,j,k,a,b,c,rfl⟩ := p.generate x
    linarith [d.mul (p.p i a * p.p j b) (p.p k c), d.mul (p.p i a) (p.p j b),
      hs i a, hs j b, hs k c]
  have hc : IsClopen S := ⟨hcl,hop⟩
  obtain ⟨v,hv,he⟩ := (show g ∈ S by rw [hc.eq_univ hne]; exact mem_univ _)
  obtain ⟨u,_,hu⟩ := first_hit h.cont (by linarith : 0 < 100*t) hv he
  exact ⟨u,hu⟩

lemma Bounds.nearby (h : d.Bounds μ t) (hu : First p d (100*t) g u) :
    ∀ᶠ x in 𝓝 g, ∀ v, First p d (100*t) x v → d.D (p.p g u) (p.p x v) < 22*t := by
  have ht := h.pos
  have hc : Continuous fun x => d.D (p.p g u) (p.p x u) :=
    h.cont.comp (continuous_const.mul (p.cont.comp (continuous_id.prodMk continuous_const)))
  have he : ∀ᶠ x in 𝓝 g, d.D (p.p g u) (p.p x u) < 5*t :=
    hc.continuousAt.eventually_lt continuousAt_const (by linarith [d.dist_self (p.p g u)])
  have he' := short_uniform (g := g) (f := fun q => d.L (p.p q.1 q.2))
    (h.cont.comp p.cont) (R := u) (b := 105*t) (fun v hv => by linarith [hu.2.2 v hv])
  filter_upwards [he,he'] with x hx hx' v hv
  have hdist : d.D (p.p x u) (p.p x v) ≤ 105*t := by
    rcases le_total u v with huv | hvu
    · rw [along]
      have h0 := hu.1
      exact le_trans (hv.2.2 _ ⟨by linarith, by linarith⟩) (by linarith)
    · rw [d.symm,along]
      have h0 := hv.1
      exact (hx' _ ⟨by linarith, by linarith⟩).le
  exact (h.dichotomy hu.2.1 hv.2.1).resolve_right (by
    linarith [d.tri (p.p g u) (p.p x u) (p.p x v)])

/-- A reversal of a one-parameter subgroup contradicts the two packing tests. -/
theorem Bounds.impossible (h : d.Bounds μ t) (p : Sweep G)
    (hbig : ∃ x, 300*t < d.L x) : False := by
  have ht := h.pos
  choose u hu using h.all_hit p hbig
  let f := fun x => p.p x (u x)
  let S := {x | d.D (f 1) (f x) < 22*t}
  have loc (x : G) : ∀ᶠ y in 𝓝 x, x ∈ S ↔ y ∈ S := by
    filter_upwards [h.nearby (hu x)] with y hy
    have hxy : d.D (f x) (f y) < 22*t := hy _ (hu y)
    have alt (z : G) : d.D (f 1) (f z) < 22*t ∨ 110*t < d.D (f 1) (f z) :=
      h.dichotomy (hu 1).2.1 (hu z).2.1
    simp only [S, mem_ofPred_eq]
    constructor
    · intro hx
      exact (alt y).resolve_right (by linarith [d.tri (f 1) (f x) (f y)])
    · intro hy
      exact (alt x).resolve_right (by linarith [d.tri (f 1) (f y) (f x), d.symm (f x) (f y)])
  have hop : IsOpen S := isOpen_iff_mem_nhds.mpr fun x hx =>
    (loc x).mono fun y hy => hy.mp hx
  have hcl : IsClosed S := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx =>
    (loc x).mono fun y hy h' => hx (hy.mpr h'))
  have hc : IsClopen S := ⟨hcl,hop⟩
  have hs : 1 ∈ S := by change d.D _ _ < _; rw [d.dist_self]; linarith
  obtain ⟨x,hx⟩ := p.reverse
  have hh : d.D (f 1) (f x) < 22*t := (show x ∈ S by
    rw [hc.eq_univ ⟨1,hs⟩]; exact mem_univ _)
  have he : First p d (100*t) x (u 1) := by
    have e (v : ℝ) : d.L (p.p x v) = d.L (p.p 1 v) := by
      rw [hx, ← zero_sub, ← p.sub, p.zero, mul_one, d.inv]
    unfold First
    simp_rw [e]
    exact hu 1
  have hnear : d.D (f x) (p.p x (u 1)) < 22*t :=
    (h.nearby (hu x)).self_of_nhds _ he
  rw [hx] at hnear
  have hfar : 110*t < d.D (p.p 1 (-u 1)) (f 1) := h.opposite (hu 1)
  linarith [d.tri (f 1) (f x) (p.p 1 (-u 1)), d.symm (f 1) (p.p 1 (-u 1))]

end Green78Compact.Length

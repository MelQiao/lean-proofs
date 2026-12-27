module

public import Solution.Packing

/-!
# Reversing the direction of rotation

For the first time a one-parameter subgroup reaches the central radius of
the annulus, the negative time must give a point in the other class. The
class at the positive time is locally constant under continuous changes of
the subgroup. Connecting a subgroup to its reversal gives a contradiction.
-/

@[expose] public section

open MeasureTheory Pointwise Topology Filter Set

namespace Green78Compact.Length

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A family of one-parameter subgroups parametrized by a connected space,
including opposite parametrizations, with a common bounded period. -/
structure Sweep (G : Type*) [Group G] [TopologicalSpace G] where
  p : G → ℝ → G
  cont : Continuous fun q : G × ℝ => p q.1 q.2
  zero : ∀ g, p g 0 = 1
  sub : ∀ g a b, (p g a)⁻¹ * p g b = p g (b - a)
  period : ℝ
  reduce : ∀ g s, ∃ u ∈ Icc 0 period, p g s = p g u
  reverse : ∃ g, ∀ s, p g s = p 1 (-s)
  generate : ∀ x : G, ∃ g h k u v w, x = p g u * p h v * p k w

variable (p : Sweep G) (d : Length G) (t : ℝ)

def First (g : G) (u : ℝ) : Prop :=
  0 ≤ u ∧ d.L (p.p g u) = t ∧ ∀ v ∈ Icc 0 u, d.L (p.p g v) ≤ t

def Large (g : G) : Prop :=
  ∃ u, 0 ≤ u ∧ 33 * t / 20 ≤ d.L (p.p g u)

lemma path_cont (g : G) : Continuous (p.p g) :=
  p.cont.comp (continuous_const.prodMk continuous_id)

variable {p d t} {g : G} {u : ℝ}

lemma along (p : Sweep G) (d : Length G) (g : G) (a b : ℝ) :
    d.D (p.p g a) (p.p g b) = d.L (p.p g (b - a)) := by rw [D, p.sub]

lemma first_hit (hc : Continuous d.L) (hp : 0 < t) (hu : 0 ≤ u) (h : t ≤ d.L (p.p g u)) :
    ∃ s, s ≤ u ∧ First p d t g s := by
  have f := hc.comp (path_cont p g)
  have he : d.L (p.p g 0) = 0 := by rw [p.zero, d.one]
  let S := Icc 0 u ∩ {s | d.L (p.p g s) = t}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_eq f continuous_const)
  have hne : S.Nonempty := by
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc hu f.continuousOn
      (show t ∈ Icc _ _ from ⟨by simpa only [Function.comp_apply,he] using hp.le, h⟩)
    exact ⟨s,hs,hs'⟩
  obtain ⟨s,hs⟩ := hS.exists_isLeast hne
  refine ⟨s, hs.1.1.2, hs.1.1.1, hs.1.2, ?_⟩
  intro v hv
  by_contra! hlt
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hv.1 f.continuousOn
    (show t ∈ Icc _ _ from ⟨by simpa only [Function.comp_apply,he] using hp.le, hlt.le⟩)
  have hsw := hs.2 (show w ∈ S from ⟨⟨hw.1, hw.2.trans (hv.2.trans hs.1.1.2)⟩,hw'⟩)
  have : w = v := hw.2.antisymm (hv.2.trans hsw)
  subst w
  exact hlt.ne (Eq.symm hw')

omit [Group G] in
lemma short_uniform {f : G × ℝ → ℝ} (hf : Continuous f) {R b : ℝ}
    (h : ∀ s ∈ Icc 0 R, f (g,s) < b) :
    ∀ᶠ g' in 𝓝 g, ∀ s ∈ Icc 0 R, f (g',s) < b := by
  obtain ⟨U,V,ho,_,hg,hv,hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := g)) (isCompact_Icc (a := 0) (b := R))
    (isOpen_lt hf (continuous_const (y := b)))
    (by rintro ⟨x,s⟩ ⟨hx,hs⟩; change x = g at hx; subst x; exact h s hs)
  filter_upwards [ho.mem_nhds (hg (mem_singleton g))] with x hx s hs
  exact hsub (show (x,s) ∈ U ×ˢ V from ⟨hx,hv hs⟩)

variable [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [IsTopologicalGroup G]
  {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [CompactSpace G] [ConnectedSpace G]

/-- On a one-parameter subgroup the first excursions in the two directions must
land on opposite sides of the annulus. -/
lemma Profile.opposite (h : d.Profile μ t) (hL : Large p d t g) :
    ∃ u, First p d t g u ∧ 19 * t / 10 ≤ d.D (p.p g (-u)) (p.p g u) := by
  have ht := h.pos
  obtain ⟨v,hv,hv'⟩ := hL
  obtain ⟨s,_,hs0,hs,hs'⟩ := first_hit h.cont (by linarith : 0 < 33 * t / 20) hv hv'
  obtain ⟨u,hus,hu⟩ := first_hit h.cont ht hs0 (by linarith : t ≤ d.L (p.p g s))
  have hu' := hu.2.1
  have hu0 := hu.1
  have hneg : d.L (p.p g (-u)) = t := by
    rw [← zero_sub, ← p.sub, p.zero, mul_one, d.inv, hu']
  have hw := hs' (s - u) ⟨by linarith, by linarith⟩
  have hus' := along p d g u s
  have hws : d.D (p.p g (s - u)) (p.p g s) = t := by
    rw [along, sub_sub_cancel, hu']
  have hmw : d.D (p.p g (-u)) (p.p g (s - u)) = 33 * t / 20 := by
    rw [along, sub_neg_eq_add, sub_add_cancel, hs]
  obtain ⟨narrow⟩ := h.split (a := t) (b := 33 * t / 20)
    (by linarith) (by linarith) (by linarith)
  have nu : d.L (p.p g u) ∈ Icc t (33 * t / 20) := ⟨hu'.ge, by linarith⟩
  have ns : d.L (p.p g s) ∈ Icc t (33 * t / 20) := ⟨by linarith,hs.le⟩
  have nm : d.L (p.p g (-u)) ∈ Icc t (33 * t / 20) := ⟨hneg.ge, by linarith⟩
  have us : narrow.side (p.p g u) ↔ narrow.side (p.p g s) := by
    by_contra hne
    linarith [narrow.diff _ _ nu ns hne]
  have hlow := d.tri 1 (p.p g u) (p.p g s)
  rw [d.one_D,d.one_D] at hlow
  have hupp := narrow.same _ _ nu ns us
  obtain ⟨wide⟩ := h.split (a := 13 * t / 20) (b := 33 * t / 20)
    (by linarith) (by linarith) (by linarith)
  have wu : d.L (p.p g u) ∈ Icc (13*t/20) (33*t/20) := ⟨by linarith, by linarith⟩
  have ws : d.L (p.p g s) ∈ Icc (13*t/20) (33*t/20) := ⟨by linarith, hs.le⟩
  have ww : d.L (p.p g (s-u)) ∈ Icc (13*t/20) (33*t/20) := ⟨by linarith, hw⟩
  have wm : d.L (p.p g (-u)) ∈ Icc (13*t/20) (33*t/20) := ⟨by linarith, by linarith⟩
  have wus : wide.side (p.p g u) ↔ wide.side (p.p g s) := by
    by_contra hne
    linarith [wide.diff _ _ wu ws hne]
  have wws : wide.side (p.p g (s-u)) ↔ wide.side (p.p g s) := by
    by_contra hne
    linarith [wide.diff _ _ ww ws hne]
  have hwu : ¬ (wide.side (p.p g (-u)) ↔ wide.side (p.p g u)) := by
    intro he
    linarith [wide.same _ _ wm ww (he.trans (wus.trans wws.symm))]
  have hnu : ¬ (narrow.side (p.p g (-u)) ↔ narrow.side (p.p g u)) := by
    intro he
    linarith [wide.diff _ _ wm wu hwu, narrow.same _ _ nm nu he]
  exact ⟨u,hu,by linarith [narrow.diff _ _ nm nu hnu]⟩

lemma Profile.all_large (h : d.Profile μ t) (p : Sweep G) (g : G) :
    Large p d t g := by
  have ht := h.pos
  have hopen : IsOpen {g | Large p d t g} := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨u,hu,hu'⟩ := h.opposite (p := p) (g := x) hx
    rw [along] at hu'
    have h0 := hu.1
    have hc : Continuous fun y => d.L (p.p y (u - -u)) :=
      h.cont.comp (p.cont.comp (continuous_id.prodMk continuous_const))
    have he : ∀ᶠ y in 𝓝 x, 33 * t / 20 < d.L (p.p y (u - -u)) :=
      continuousAt_const.eventually_lt hc.continuousAt (by linarith)
    exact he.mono fun y hy => ⟨u - -u,by linarith,hy.le⟩
  have hclosed : IsClosed {g | Large p d t g} := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hh : ∀ s ∈ Icc 0 p.period, d.L (p.p x s) < 33 * t / 20 := by
      intro s hs
      exact lt_of_not_ge fun h' => hx ⟨s,hs.1,h'⟩
    have he := short_uniform (g := x) (f := fun q => d.L (p.p q.1 q.2))
      (h.cont.comp p.cont) hh
    refine he.mono fun y hy h' => ?_
    obtain ⟨s,_,hs⟩ := h'
    obtain ⟨v,hv,ev⟩ := p.reduce y s
    rw [ev] at hs
    exact (hy v hv).not_ge hs
  have hne : {g | Large p d t g}.Nonempty := by
    by_contra hn
    have hs (g : G) (s : ℝ) : d.L (p.p g s) < 33 * t / 20 := by
      obtain ⟨v,hv,ev⟩ := p.reduce g s
      rw [ev]
      exact lt_of_not_ge fun h' => hn ⟨g,v,hv.1,h'⟩
    have he : d.ball (5*t) = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨i,j,k,a,b,c,rfl⟩ := p.generate x
      change d.L _ ≤ _
      linarith [d.mul (p.p i a * p.p j b) (p.p k c), d.mul (p.p i a) (p.p j b),
        hs i a, hs j b, hs k c]
    have hμ := h.upper (5*t) (by linarith) le_rfl
    rw [he, measureReal_def, measure_univ, ENNReal.toReal_one] at hμ
    linarith [h.small]
  have hc : IsClopen {g | Large p d t g} := ⟨hclosed, hopen⟩
  exact (show g ∈ {g | Large p d t g} by rw [hc.eq_univ hne]; exact mem_univ _)

omit [T2Space G] [BorelSpace G] [SecondCountableTopology G] [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [CompactSpace G] [ConnectedSpace G] in
/-- The side of a first excursion is locally constant in the family parameter. -/
lemma Profile.locally_constant (h : d.Profile μ t) (s : d.Split t t (t/20))
    (hu : First p d t g u) :
    ∀ᶠ x in 𝓝 g, ∀ v, First p d t x v → (s.side (p.p g u) ↔ s.side (p.p x v)) := by
  have ht := h.pos
  have hc : Continuous fun x => d.D (p.p g u) (p.p x u) :=
    h.cont.comp (continuous_const.mul (p.cont.comp (continuous_id.prodMk continuous_const)))
  have hh : d.D (p.p g u) (p.p g u) = 0 := by rw [D,inv_mul_cancel,d.one]
  have he : ∀ᶠ x in 𝓝 g, d.D (p.p g u) (p.p x u) < t / 4 :=
    hc.continuousAt.eventually_lt continuousAt_const (by linarith)
  have he' := short_uniform (g := g) (f := fun q => d.L (p.p q.1 q.2))
    (h.cont.comp p.cont) (R := u) (b := 5*t/4) (fun v hv => by linarith [hu.2.2 v hv])
  filter_upwards [he,he'] with x hx hx' v hv
  have hdist : d.D (p.p x u) (p.p x v) ≤ 5 * t / 4 := by
    rcases le_total u v with huv | hvu
    · rw [along]
      have h0 := hu.1
      exact le_trans (hv.2.2 _ ⟨by linarith, by linarith⟩) (by linarith)
    · rw [d.symm,along]
      have h0 := hv.1
      exact (hx' _ ⟨by linarith, by linarith⟩).le
  by_contra hn
  have h1 : d.L (p.p g u) ∈ Icc t t := ⟨hu.2.1.ge,hu.2.1.le⟩
  have h2 : d.L (p.p x v) ∈ Icc t t := ⟨hv.2.1.ge,hv.2.1.le⟩
  linarith [s.diff _ _ h1 h2 hn, d.tri (p.p g u) (p.p x u) (p.p x v)]

/-- A sweep connecting conjugate rotations to their reversals rules out a
near-linear volume profile. -/
theorem Profile.impossible (h : d.Profile μ t) (p : Sweep G) : False := by
  have ht := h.pos
  obtain ⟨s⟩ := h.split (a := t) (b := t) (by linarith) le_rfl (by linarith)
  choose u hu using fun x => h.opposite (h.all_large p x)
  let P := fun x => s.side (p.p x (u x))
  let S := {x | P 1 ↔ P x}
  have loc (x : G) : ∀ᶠ y in 𝓝 x, P x ↔ P y :=
    (h.locally_constant s (hu x).1).mono fun y hy => hy (u y) (hu y).1
  have hop : IsOpen S := isOpen_iff_mem_nhds.mpr fun x hx =>
    (loc x).mono fun y hy => Iff.trans hx hy
  have hcl : IsClosed S := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx =>
    (loc x).mono fun y hy h' => hx (Iff.trans h' hy.symm))
  have hc : IsClopen S := ⟨hcl,hop⟩
  obtain ⟨x,hx⟩ := p.reverse
  have hs : P 1 ↔ P x := (show x ∈ S by rw [hc.eq_univ ⟨1, Iff.rfl⟩]; exact mem_univ _)
  have he : First p d t x (u 1) := by
    have e (v : ℝ) : d.L (p.p x v) = d.L (p.p 1 v) := by
      rw [hx, ← zero_sub, ← p.sub, p.zero, mul_one, d.inv]
    unfold First
    simp_rw [e]
    exact (hu 1).1
  have hes := (h.locally_constant s (hu x).1).self_of_nhds (u 1) he
  have h1 := (hu 1).1.2.1
  have h2 := he.2.1
  have hsame := s.same _ _ (show d.L (p.p x (u 1)) ∈ Icc t t from ⟨h2.ge,h2.le⟩)
    (show d.L (p.p 1 (u 1)) ∈ Icc t t from ⟨h1.ge,h1.le⟩) (hs.trans hes).symm
  rw [hx] at hsame
  linarith [(hu 1).2]

end Green78Compact.Length

module

public import Solution.Incidences
public import Mathlib.Analysis.Convex.Continuous

/-!
# Upper graphs of Minkowski sums

We use the graph only where the vertical fibre meets D + int B. The two
supporting vertical lines will be counted separately. Here D and B are
centrally symmetric and B is strictly convex.
-/

@[expose] public section

namespace Erdos956Upper

open scoped Pointwise
open Set

structure Body where
  D : Set Pt
  B : Set Pt
  compactD : IsCompact D
  compactB : IsCompact B
  convexD : Convex ℝ D
  strictB : StrictConvex ℝ B
  zeroD : 0 ∈ D
  zeroB : 0 ∈ interior B
  symD : ∀ x ∈ D, -x ∈ D
  symB : ∀ x ∈ B, -x ∈ B

namespace Body

variable (A : Body)

def K := A.D + A.B

def U := A.D + interior A.B

lemma compact : IsCompact A.K := A.compactD.add A.compactB

lemma convex : Convex ℝ A.K := A.convexD.add A.strictB.convex

lemma sym {x : Pt} (h : x ∈ A.K) : -x ∈ A.K := by
  obtain ⟨d, hd, b, hb, rfl⟩ := Set.mem_add.mp h
  exact Set.mem_add.mpr ⟨-d, A.symD d hd, -b, A.symB b hb, (neg_add _ _).symm⟩

lemma symU {x : Pt} (h : x ∈ A.U) : -x ∈ A.U := by
  obtain ⟨d, hd, b, hb, rfl⟩ := Set.mem_add.mp h
  refine Set.mem_add.mpr ⟨-d, A.symD d hd, -b, ?_, (neg_add _ _).symm⟩
  have hs : Neg.neg ⁻¹' A.B ⊆ A.B := fun z hz =>
    by simpa using A.symB (-z) hz
  apply interior_mono hs
  apply preimage_interior_subset_interior_preimage continuous_neg
  simpa using hb

lemma openU : IsOpen A.U := isOpen_interior.add_left

lemma zeroU : 0 ∈ A.U := Set.mem_add.mpr ⟨0, A.zeroD, 0, A.zeroB, add_zero _⟩

lemma sub : A.U ⊆ A.K := Set.add_subset_add_left interior_subset

lemma combo {p q : Pt} (hp : p ∈ A.U) (hq : q ∈ A.K) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a • p + b • q ∈ A.U := by
  obtain ⟨d, hd, u, hu, rfl⟩ := Set.mem_add.mp hp
  obtain ⟨e, he, v, hv, rfl⟩ := Set.mem_add.mp hq
  exact Set.mem_add.mpr ⟨_, A.convexD hd he ha.le hb.le hab,
    _, A.strictB.convex.combo_interior_self_mem_interior hu hv ha hb.le hab, by module⟩

/-- A chord of the sum which stays on the boundary has identical ball
components at both ends. Thus the entire chord is a translate of one in D. -/
lemma flat {p q : Pt} (hp : p ∈ A.K) (hq : q ∈ A.K) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (h : a • p + b • q ∉ A.U) :
    (a • p + b • q) - p ∈ A.D - A.D := by
  obtain ⟨d, hd, u, hu, rfl⟩ := Set.mem_add.mp hp
  obtain ⟨e, he, v, hv, rfl⟩ := Set.mem_add.mp hq
  have hm := A.convexD hd he ha.le hb.le hab
  have huv : u = v := by
    by_contra hne
    exact h (Set.mem_add.mpr ⟨_, hm, _, A.strictB hu hv hne ha hb hab, by module⟩)
  subst v
  exact Set.mem_sub.mpr ⟨_, hm, d, hd, by linear_combination (norm := module) -hab • u⟩

noncomputable def height (x : ℝ) := sSup (Prod.snd '' (A.K ∩ {z | z.1 = x}))

lemma compact_slice (x : ℝ) : IsCompact (Prod.snd '' (A.K ∩ {z | z.1 = x})) :=
  (A.compact.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

lemma le_height {z : Pt} (hz : z ∈ A.K) : z.2 ≤ A.height z.1 :=
  le_csSup (A.compact_slice _).bddAbove ⟨z, ⟨hz, rfl⟩, rfl⟩

lemma height_mem {x : ℝ} (hx : x ∈ Prod.fst '' A.K) : (x, A.height x) ∈ A.K := by
  obtain ⟨p, hp, rfl⟩ := hx
  have hm : A.height p.1 ∈ Prod.snd '' (A.K ∩ {z | z.1 = p.1}) :=
    (A.compact_slice _).sSup_mem ⟨_, p, ⟨hp, rfl⟩, rfl⟩
  obtain ⟨q, ⟨hq, hq'⟩, he⟩ := hm
  change q.1 = p.1 at hq'
  rw [← he, ← hq']
  exact hq

lemma concave : ConcaveOn ℝ (Prod.fst '' A.K) A.height := by
  refine ⟨A.convex.linear_image (LinearMap.fst ℝ ℝ ℝ), ?_⟩
  intro x hx y hy a b ha hb hab
  exact A.le_height (A.convex (A.height_mem hx) (A.height_mem hy) ha hb hab)

def domain := Prod.fst '' A.U

lemma domain_interval {x y : ℝ} (hx : x ∈ A.domain) (hy : y ∈ A.domain) :
    Icc x y ⊆ A.domain :=
  ((A.convexD.add A.strictB.convex.interior).linear_image
    (LinearMap.fst ℝ ℝ ℝ)).ordConnected.out hx hy

lemma continuous_height : ContinuousOn A.height A.domain :=
  A.concave.continuousOn_interior.mono <| interior_maximal
    (Set.image_mono A.sub) (isOpenMap_fst _ A.openU)

/-- A point on the top of its vertical section, away from the two extreme fibres. -/
def Upper (p : Pt) : Prop := p.1 ∈ A.domain ∧ p.2 = A.height p.1

lemma upper_mem {p : Pt} (h : A.Upper p) : p ∈ A.K := by
  have ht := A.height_mem (Set.image_mono A.sub h.1)
  rwa [← h.2, Prod.mk.eta] at ht

lemma upper_le {p z : Pt} (h : A.Upper p) (hz : z ∈ A.K) (he : z.1 = p.1) :
    z.2 ≤ p.2 := by rw [h.2, ← he]; exact A.le_height hz

lemma upper_out {p : Pt} (h : A.Upper p) : p ∉ A.U := by
  intro hu
  have ho := A.openU.preimage (show Continuous (fun y : ℝ => (p.1, y)) by fun_prop)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (show p.2 ∈ _ from hu))
  obtain ⟨t, ht, ht'⟩ := exists_between (show p.2 < p.2 + r by linarith)
  have hm : (p.1, t) ∈ A.U := hsub (show t ∈ Metric.ball p.2 r by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  exact ht.not_ge (A.upper_le h (A.sub hm) rfl)

lemma upper_of_below {p u : Pt} (hp : p ∈ A.K) (hout : p ∉ A.U)
    (hu : u ∈ A.U) (he : u.1 = p.1) (hlt : u.2 < p.2) : A.Upper p := by
  refine ⟨⟨_, hu, he⟩, (A.le_height hp).eq_or_lt.resolve_right fun hlt' => ?_⟩
  have hseg : p.2 ∈ openSegment ℝ u.2 (A.height p.1) := by
    rw [openSegment_eq_Ioo (hlt.trans hlt')]
    exact ⟨hlt, hlt'⟩
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
  apply hout
  convert A.combo hu (A.height_mem ⟨p, hp, rfl⟩) ha hb hab using 1
  apply Prod.ext
  · change p.1 = a * u.1 + b * p.1
    rw [he, ← add_mul, hab, one_mul]
  · exact heq.symm

/-- A positive abscissa outside the domain can occur only at the rightmost fibre. -/
lemma rightmost {p : Pt} (hp : 0 < p.1) (h : p.1 ∉ A.domain) :
    ∀ q ∈ A.K, q.1 ≤ p.1 := by
  intro q hq
  by_contra! hlt
  have hseg : p.1 ∈ openSegment ℝ 0 q.1 := by
    rw [openSegment_eq_Ioo (hp.trans hlt)]
    exact ⟨hp, hlt⟩
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
  exact h ⟨_, A.combo A.zeroU hq ha hb hab, heq⟩

lemma orient {p : Pt} (hp : p ∈ A.K) (hout : p ∉ A.U) (hpos : 0 < p.1) :
    A.Upper p ∨ A.Upper (-p) ∨ (∀ q ∈ A.K, q.1 ≤ p.1) := by
  by_cases hd : p.1 ∈ A.domain
  · obtain ⟨u, hu, he⟩ := hd
    rcases lt_trichotomy u.2 p.2 with hlt | heq | hgt
    · exact Or.inl (A.upper_of_below hp hout hu he hlt)
    · exact (hout (Prod.ext he heq ▸ hu)).elim
    · exact Or.inr (Or.inl (A.upper_of_below (A.sym hp)
        (fun h => hout (by simpa using A.symU h)) (A.symU hu)
        (congrArg Neg.neg he) (neg_lt_neg hgt)))
  · exact Or.inr (Or.inr (A.rightmost hpos hd))

end Body

end Erdos956Upper

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Set.Card

/-!
# Central sections of symmetric convex bodies

Definitions and target adapted from FormalConjectures/Paper/KoldobskyDiscreteSlicing.lean
at 685248b9d6c7d694d8f07fa39723ebd7d4c32768.
See Freyer–Henk, Corollary 1.2, https://arxiv.org/abs/2303.15976.
The finite counting argument below is inspired by Regev, Theorem 3.1,
https://arxiv.org/abs/1608.04945.

## Proof outline

Choose a matrix M of lattice points of K maximizing the absolute determinant D.
Convexity bounds D by n^n times the volume. Cramer's rule bounds every integral
pairing with a point in K by n times the largest absolute coordinate of M y.

* For volume radius at most 10^n, pigeonhole a box modulo the image of M.
  This gives many short integral functionals. On each point of K many pairs agree.
  Double counting yields one nonzero difference annihilating a large fraction.
* For larger volume radius, choose y minimizing the maximum absolute coordinate W
  of M y among nonzero integer y. Pigeonholing as above controls W. Choose a most
  populous affine fiber of y. If W is small, one parity class in this fiber yields
  enough integer half-differences in the central fiber.
* If W is large, elementary transference gives small representatives of every
  residue class in the lattice perpendicular to y. Modulo 2 they supply independent
  short directions. Repeatedly add a reflected copy and the two-point sets of these
  directions. A discrete Brunn–Minkowski estimate controls the growth from below.
  For a power of two m between n and 2n this produces at least m^(n-1) times as
  many points in a slightly enlarged m-fold dilation. Grouping modulo m+1 and
  subtracting small representatives compresses each class into the central fiber.

These estimates suffice with a cubic factor. The final step uses log n ≥ log 2 to
recover the stated logarithmic factor. The proof follows a different route from the
flatness and volume comparison results used in the paper.
-/

@[expose] public section

open MeasureTheory Matrix Module
open scoped Pointwise

namespace KoldobskyUpper

/-- The standard integer lattice $\mathbb{Z}^n \subset \mathbb{R}^n$. -/
def intLattice (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Set.range fun z : Fin n → ℤ => WithLp.toLp 2 fun i => (z i : ℝ)

/-- The central hyperplane $y^\perp = \{x \in \mathbb{R}^n : \langle x, y \rangle = 0\}$
orthogonal to $y$. -/
def centralHyperplane {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | inner ℝ x y = 0}

variable {n : ℕ}

private abbrev ZVec (n : ℕ) := Fin n → ℤ
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def pt (x : ZVec n) : E n :=
  WithLp.toLp 2 fun i => (x i : ℝ)

private theorem pt_injective : Function.Injective (pt (n := n)) := by
  intro x y h
  funext i
  exact_mod_cast (show (x i : ℝ) = y i from congrArg (fun p : E n => p i) h)

private theorem finite_points {K : Set (E n)} (hc : IsCompact K) :
    (pt ⁻¹' K).Finite := by
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_int_gt r
  refine (Set.Finite.pi' (fun _ : Fin n => Set.finite_Icc (-N) N)).subset ?_
  intro z hz i
  have h := (PiLp.norm_apply_le (pt z) i).trans
    (show ‖pt z‖ ≤ r by simpa [Metric.mem_closedBall] using hr hz)
  change ‖(z i : ℝ)‖ ≤ r at h
  rw [Real.norm_eq_abs] at h
  exact abs_le.mp (by exact_mod_cast h.trans hN.le)

private theorem det_cast (v : Fin n → ZVec n) :
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det (pt ∘ v) =
    ((Matrix.of v).det : ℝ) := by
  rw [Basis.det_apply, ← Matrix.det_transpose (Matrix.of v)]
  change _ = (Int.castRingHom ℝ) _
  rw [RingHom.map_det]
  congr 1

private theorem full_matrix {K : Set (E n)}
    (hs : Submodule.span ℝ (K ∩ intLattice n) = ⊤) :
    ∃ v : Fin n → ZVec n, (∀ i, pt (v i) ∈ K) ∧ (Matrix.of v).det ≠ 0 := by
  classical
  obtain ⟨s, hsub, hsp, hli⟩ := exists_linearIndependent ℝ (K ∩ intLattice n)
  let b := Basis.mk hli (by rw [Subtype.range_coe, hsp, hs])
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let c := b.reindex (b.indexEquiv e)
  have hc (i : Fin n) : c i ∈ K ∩ intLattice n := by
    simp only [c, Basis.reindex_apply, b, Basis.mk_apply]
    exact hsub (Subtype.property _)
  choose v hv using fun i => (hc i).2
  have heq : pt ∘ v = ⇑c := funext hv
  refine ⟨v, fun i => (show pt (v i) = c i from hv i).symm ▸ (hc i).1, ?_⟩
  intro hz
  apply (e.isUnit_det c).ne_zero
  rw [← heq, det_cast, hz, Int.cast_zero]

private theorem volume_bound {K : Set (E n)} (hn : 0 < n)
    (h : Convex ℝ K) (hc : IsCompact K) (h0 : 0 ∈ K)
    (v : Fin n → ZVec n) (hv : ∀ i, pt (v i) ∈ K) :
    ((Matrix.of v).det.natAbs : ℝ) ≤ (n : ℝ) ^ n * volume.real K := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : parallelepiped (pt ∘ v) ⊆ (n : ℝ) • K := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' (i : Fin n) : t i • pt (v i) ∈ K := by
      simpa using h (hv i) h0 (ht.1 i) (sub_nonneg.mpr (ht.2 i))
        (add_sub_cancel _ _)
    refine ⟨_, h.sum_mem (t := Finset.univ) (w := fun _ => (n : ℝ)⁻¹)
      (fun _ _ => by positivity) ?_ (fun i _ => ht' i), ?_⟩
    · simp [hn.ne']
    · simp [Finset.smul_sum, smul_smul, hn.ne']
  have hm := measure_mono (μ := volume) hsub
  rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_nonneg (by positivity),
    ← (EuclideanSpace.basisFun (Fin n) ℝ).addHaar_eq_volume,
    Measure.addHaar_parallelepiped, det_cast,
    (EuclideanSpace.basisFun (Fin n) ℝ).addHaar_eq_volume] at hm
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc.measure_ne_top) hm
  simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal, abs_nonneg,
    Int.cast_abs, Nat.cast_natAbs] using hr

private theorem max_matrix {K : Set (E n)} (hc : IsCompact K)
    (hs : Submodule.span ℝ (K ∩ intLattice n) = ⊤) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ, M.det ≠ 0 ∧ (∀ i, pt (M i) ∈ K) ∧
    ∀ x : ZVec n, pt x ∈ K → ∀ i, |(Mᵀ.cramer x) i| ≤ |M.det| := by
  classical
  obtain ⟨v, hv, hv'⟩ := full_matrix hs
  let S := (Set.Finite.pi' (fun _ : Fin n => finite_points hc)).toFinset
  have mem (u : Fin n → ZVec n) : u ∈ S ↔ ∀ i, pt (u i) ∈ K := Set.Finite.mem_toFinset _
  obtain ⟨u, hu, hmax⟩ := S.exists_max_image (fun w => |(Matrix.of w).det|) ⟨v, (mem v).2 hv⟩
  refine ⟨Matrix.of u, abs_pos.mp ((abs_pos.mpr hv').trans_le
    (hmax _ ((mem v).2 hv))), (mem u).1 hu, ?_⟩
  intro x hx i
  rw [Matrix.cramer_apply, Matrix.updateCol_transpose, Matrix.det_transpose]
  apply hmax ((Matrix.of u).updateRow i x)
  refine (mem _).2 fun j => ?_
  by_cases hj : j = i
  · simpa [hj]
  · simp only [Matrix.updateRow_ne hj]; exact (mem u).1 hu j

private theorem pairing_bound {M : Matrix (Fin n) (Fin n) ℤ} (hd : M.det ≠ 0)
    {x y : ZVec n} (hx : ∀ i, |(Mᵀ.cramer x) i| ≤ |M.det|)
    {t : ℕ} (hy : ∀ i, |(M *ᵥ y) i| ≤ t) : |y ⬝ᵥ x| ≤ ↑(n * t) := by
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hd)
  rw [← abs_mul, ← smul_eq_mul, ← dotProduct_smul,
    ← M.det_transpose, ← Matrix.mulVec_cramer, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, Matrix.det_transpose, dotProduct]
  calc
    _ ≤ ∑ i, |(M *ᵥ y) i * (Mᵀ.cramer x) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, (t : ℤ) * |M.det| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hy i) (hx i) (abs_nonneg _) (by positivity)
    _ = _ := by simp; ring

private theorem quotient_card {M : Matrix (Fin n) (Fin n) ℤ} (hd : M.det ≠ 0) :
    Nat.card (ZVec n ⧸ LinearMap.range (Matrix.toLin' M)) = M.det.natAbs := by
  have hi : Function.Injective (Matrix.toLin' M) :=
    Matrix.mulVec_injective_iff.mpr (Matrix.linearIndependent_cols_of_det_ne_zero hd)
  rw [← Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective _ hi),
    ← LinearMap.det_toLin' M]
  rfl

/-- A large family of short integer functionals obtained by taking differences in
a single coset of the lattice of values on the selected rows. -/
private theorem short_forms {M : Matrix (Fin n) (Fin n) ℤ} (hd : M.det ≠ 0)
    {t m : ℕ} (hm : 0 < m) (hsize : M.det.natAbs * m ≤ t ^ n) :
    ∃ Y : Finset (ZVec n), Y.card = m ∧ ∀ y ∈ Y, ∀ i, |(M *ᵥ y) i| ≤ t := by
  classical
  let N := LinearMap.range (Matrix.toLin' M)
  let Q := ZVec n ⧸ N
  have hq : Nat.card Q = M.det.natAbs := quotient_card hd
  let _ : Finite Q := Nat.finite_of_card_ne_zero (hq ▸ Int.natAbs_ne_zero.mpr hd)
  let _ : Fintype Q := Fintype.ofFinite Q
  let box (a : Fin n → Fin t) : ZVec n := fun i => ((a i).val : ℤ)
  let f (a : Fin n → Fin t) : Q := Submodule.Quotient.mk (box a)
  have hsize' : (Finset.univ : Finset Q).card * m ≤
      (Finset.univ : Finset (Fin n → Fin t)).card := by
    rw [Nat.card_eq_fintype_card] at hq
    simpa [hq, Fintype.card_fun] using hsize
  obtain ⟨q, _, hlarge⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := f) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty hsize'
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hlarge
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (hm.trans_eq hcard.symm)
  have hf (a) (ha : a ∈ S) : f a = q := (Finset.mem_filter.mp (hS ha)).2
  have hex (a) (ha : a ∈ S) : ∃ y, M *ᵥ y = box a - box a₀ :=
    (Submodule.Quotient.eq N).mp ((hf a ha).trans (hf _ ha₀).symm)
  choose! g hg using hex
  refine ⟨S.image g, (Finset.card_image_of_injOn ?_).trans hcard, ?_⟩
  · intro a ha b hb hab
    have h : box a = box b := sub_left_injective
      (show box a - box a₀ = box b - box a₀ by rw [← hg a ha, ← hg b hb, hab])
    funext i
    exact Fin.ext (by exact_mod_cast (show ((a i).val : ℤ) = (b i).val from congrFun h i))
  · intro y hy i
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    rw [hg a ha, Pi.sub_apply]
    dsimp [box]
    rw [abs_le]
    constructor <;> omega

/-- At most one element per value can be the only one in its fiber. -/
private theorem collisions {α : Type} [DecidableEq α] (Y : Finset α) (f : α → ℤ)
    (V : Finset ℤ) (hf : ∀ y ∈ Y, f y ∈ V) :
    Y.card ≤ V.card + ((Y ×ˢ Y).filter (fun p => p.1 ≠ p.2 ∧ f p.1 = f p.2)).card := by
  classical
  let P (y : α) := ∃ z ∈ Y, y ≠ z ∧ f y = f z
  have ha : (Y.filter (fun y => ¬P y)).card ≤ V.card := by
    apply Finset.card_le_card_of_injOn f
    · intro y hy
      exact hf _ (Finset.mem_filter.mp hy).1
    · intro y hy z hz he
      by_contra hne
      exact (Finset.mem_filter.mp hy).2 ⟨z, (Finset.mem_filter.mp hz).1, hne, he⟩
  have hb : (Y.filter P).card ≤
      ((Y ×ˢ Y).filter (fun p => p.1 ≠ p.2 ∧ f p.1 = f p.2)).card := by
    refine le_trans (b := (Finset.image Prod.fst _).card)
      (Finset.card_le_card ?_) Finset.card_image_le
    intro y hy
    obtain ⟨hy, z, hz, hne, he⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_image.mpr ⟨(y, z),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hz⟩, hne, he⟩, rfl⟩
  have := Finset.card_filter_add_card_filter_not (s := Y) P
  omega

/-- Count agreements on pairs of distinct functionals, first by points and then by pairs. -/
private theorem count_sections (S Y : Finset (ZVec n)) (V : Finset ℤ)
    (hsize : Y.card = 2 * V.card) (hpos : 0 < V.card)
    (hY : ∀ x ∈ S, ∀ y ∈ Y, y ⬝ᵥ x ∈ V) :
    ∃ y : ZVec n, y ≠ 0 ∧ S.card ≤ 4 * V.card * (S.filter fun x => y ⬝ᵥ x = 0).card := by
  classical
  let R (x : ZVec n) (p : ZVec n × ZVec n) := p.1 ≠ p.2 ∧ p.1 ⬝ᵥ x = p.2 ⬝ᵥ x
  let U := Y ×ˢ Y
  have hu : U.card = (2 * V.card) * (2 * V.card) := by simp [U, hsize]
  have hne : U.Nonempty := Finset.card_pos.mp (by rw [hu]; positivity)
  obtain ⟨p, _, hp⟩ := U.exists_max_image
    (fun p => (S.filter (fun x => R x p)).card) hne
  have h1 : S.card * V.card ≤ U.card * (S.filter (fun x => R x p)).card := by
    calc
      _ = ∑ _ ∈ S, V.card := by simp
      _ ≤ ∑ x ∈ S, (U.filter (R x)).card := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hc := collisions Y (fun y => y ⬝ᵥ x) V (hY x hx)
        change Y.card ≤ V.card + (U.filter (R x)).card at hc
        omega
      _ = ∑ q ∈ U, (S.filter (fun x => R x q)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      _ ≤ _ := Finset.sum_le_card_nsmul U _ _ hp
  rw [hu] at h1
  have h2 : S.card ≤ 4 * V.card * (S.filter (fun x => R x p)).card := by
    apply le_of_mul_le_mul_right _ hpos
    exact h1.trans_eq (by ring)
  by_cases h : p.1 = p.2
  · have hs : S.card = 0 := by simpa [R, h] using h2
    have hy : 1 < Y.card := by omega
    obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp hy
    exact ⟨a - b, sub_ne_zero.mpr hab, by rw [hs]; exact Nat.zero_le _⟩
  · refine ⟨p.1 - p.2, sub_ne_zero.mpr h, ?_⟩
    simpa [R, h, sub_dotProduct, sub_eq_zero] using h2

private theorem transfer {K : Set (E n)} (S : Finset (ZVec n))
    (hS : ∀ x, x ∈ S ↔ pt x ∈ K) (y : ZVec n) :
    (K ∩ intLattice n).ncard = S.card ∧
    (K ∩ centralHyperplane (pt y) ∩ intLattice n).ncard =
      (S.filter (fun x => y ⬝ᵥ x = 0)).card := by
  have h (x : ZVec n) : inner ℝ (pt x) (pt y) = (↑(y ⬝ᵥ x) : ℝ) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, pt, dotProduct]
  have h1 : K ∩ intLattice n = pt '' (S : Set (ZVec n)) := by
    ext x
    constructor
    · rintro ⟨hx, z, rfl⟩
      exact ⟨z, (hS z).2 hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(hS z).1 hz, z, rfl⟩
  have h2 : K ∩ centralHyperplane (pt y) ∩ intLattice n =
      pt '' ((S.filter (fun x => y ⬝ᵥ x = 0)) : Set (ZVec n)) := by
    ext x
    constructor
    · rintro ⟨⟨hx, ho⟩, z, rfl⟩
      change inner ℝ (pt z) (pt y) = 0 at ho
      rw [h, Int.cast_eq_zero] at ho
      exact ⟨z, Finset.mem_filter.mpr ⟨(hS z).2 hx, ho⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hz, ho⟩ := Finset.mem_filter.mp hz
      exact ⟨⟨(hS z).1 hz, by show inner ℝ (pt z) (pt y) = 0; rw [h, ho, Int.cast_zero]⟩,
        z, rfl⟩
  rw [h1, h2, Set.ncard_image_of_injective _ pt_injective,
    Set.ncard_image_of_injective _ pt_injective, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact ⟨rfl, rfl⟩

private theorem from_matrix {K : Set (E n)} (hc : IsCompact K)
    {M : Matrix (Fin n) (Fin n) ℤ} (hd : M.det ≠ 0)
    (hmax : ∀ x : ZVec n, pt x ∈ K → ∀ i, |(Mᵀ.cramer x) i| ≤ |M.det|)
    {t : ℕ} (ht : M.det.natAbs * (2 * (2 * (n * t) + 1)) ≤ t ^ n) :
    ∃ y : E n, y ≠ 0 ∧ (K ∩ intLattice n).ncard ≤
      4 * (2 * (n * t) + 1) * (K ∩ centralHyperplane y ∩ intLattice n).ncard := by
  let S := (finite_points hc).toFinset
  have hS (x) : x ∈ S ↔ pt x ∈ K := Set.Finite.mem_toFinset _
  let V := Finset.Icc (-(↑(n * t) : ℤ)) ↑(n * t)
  have hv : V.card = 2 * (n * t) + 1 := by
    rw [Int.card_Icc]
    omega
  obtain ⟨Y, hY, hy⟩ := short_forms hd (by positivity) ht
  have hpair (x) (hx : x ∈ S) (y) (hy' : y ∈ Y) : y ⬝ᵥ x ∈ V :=
    Finset.mem_Icc.mpr (abs_le.mp (pairing_bound hd (hmax _ ((hS x).1 hx)) (hy y hy')))
  obtain ⟨y, hne, hcard⟩ := count_sections S Y V (by rw [hY, hv]) (by rw [hv]; positivity) hpair
  obtain ⟨h1, h2⟩ := transfer S hS y
  rw [hv] at hcard
  exact ⟨pt y, fun he => hne (pt_injective (he.trans (by ext; simp [pt]))), by rwa [h1, h2]⟩

private theorem powers (hn : 2 ≤ n) :
    (77400 : ℝ) * n ^ 3 ≤ 1280 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    rw [pow_succ (1280 : ℝ) n, Nat.cast_succ]
    calc
      _ ≤ 77400 * (2 * (n : ℝ)) ^ 3 := by gcongr; linarith
      _ = 8 * (77400 * (n : ℝ) ^ 3) := by ring
      _ ≤ _ := by linarith [show (0 : ℝ) ≤ 1280 ^ n by positivity]

/-- Pick a box large enough to force collisions on every point. -/
private theorem parameters {D : ℕ} {r : ℝ} (hn : 2 ≤ n) (hd : 0 < D) (hr : 0 ≤ r)
    (hD : (D : ℝ) ≤ ((n : ℝ) * r) ^ n) (hr' : r ≤ 10 ^ n) :
    ∃ t : ℕ, D * (2 * (2 * (n * t) + 1)) ≤ t ^ n ∧
      (4 * (2 * ((n : ℝ) * t) + 1)) ≤ 154800 * (n : ℝ) ^ 3 * r := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ n * r := by
    by_contra! hx
    have hp := pow_lt_one₀ (show 0 ≤ (n : ℝ) * r by positivity) hx (show n ≠ 0 by omega)
    exact hp.not_ge ((show (1 : ℝ) ≤ D by exact_mod_cast hd).trans hD)
  let t := ⌈12800 * (n : ℝ) ^ 2 * r⌉₊
  have ht : 12800 * (n : ℝ) ^ 2 * r ≤ t := Nat.le_ceil _
  have h2 : 1 ≤ (n : ℝ) ^ 2 * r := by nlinarith
  have ht' : (t : ℝ) ≤ 12900 * (n : ℝ) ^ 2 * r := by
    have : (t : ℝ) < 12800 * (n : ℝ) ^ 2 * r + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have h3 : 1 ≤ (n : ℝ) * t := by
    have : (1 : ℝ) ≤ t := by linarith
    nlinarith
  have h4 : (n : ℝ) * t ≤ 12900 * (n : ℝ) ^ 3 * r := by
    nlinarith [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨t, ?_, by linarith⟩
  have h5 : 2 * (2 * ((n : ℝ) * t) + 1) ≤ (12800 * (n : ℝ)) ^ n := by
    calc
      _ ≤ 77400 * (n : ℝ) ^ 3 * r := by linarith
      _ ≤ 1280 ^ n * 10 ^ n := by gcongr; exact powers hn
      _ = (12800 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      _ ≤ _ := by gcongr; linarith
  have h6 : (D : ℝ) * (2 * (2 * ((n : ℝ) * t) + 1)) ≤ (t : ℝ) ^ n := by
    calc
      _ ≤ ((n : ℝ) * r) ^ n * (12800 * (n : ℝ)) ^ n := by gcongr
      _ = (12800 * (n : ℝ) ^ 2 * r) ^ n := by rw [← mul_pow]; ring
      _ ≤ _ := by gcongr
  exact_mod_cast h6

/-- A uniform polynomial estimate when the volume radius is at most 10^n. -/
private theorem bounded_volume (n : ℕ) (hn : 2 ≤ n) (K : Set (EuclideanSpace ℝ (Fin n)))
    (h : Convex ℝ K) (hc : IsCompact K) (hs : ∀ x ∈ K, -x ∈ K)
    (hspan : Submodule.span ℝ (K ∩ intLattice n) = ⊤)
    (hvol : (volume.real K) ^ ((1 : ℝ) / n) ≤ 10 ^ n) :
    ∃ y : EuclideanSpace ℝ (Fin n), y ≠ 0 ∧
      ((K ∩ intLattice n).ncard : ℝ) ≤
        154800 * (n : ℝ) ^ 3 * (volume.real K) ^ ((1 : ℝ) / n) *
          ((K ∩ centralHyperplane y ∩ intLattice n).ncard : ℝ) := by
  obtain ⟨M, hd, hm, hmax⟩ := max_matrix hc hspan
  have hn' : 0 < n := by omega
  have h0 : 0 ∈ K := by
    let i : Fin n := ⟨0, hn'⟩
    simpa using h (hm i) (hs _ (hm i)) (show (0 : ℝ) ≤ 1/2 by norm_num)
      (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hD : (M.det.natAbs : ℝ) ≤ ((n : ℝ) * volume.real K ^ ((1 : ℝ) / n)) ^ n := by
    rw [mul_pow, one_div, Real.rpow_inv_natCast_pow
      (show 0 ≤ volume.real K from ENNReal.toReal_nonneg) hn'.ne']
    exact volume_bound hn' h hc h0 M hm
  obtain ⟨t, ht, hbound⟩ := parameters hn (Int.natAbs_pos.mpr hd)
    (Real.rpow_nonneg (show 0 ≤ volume.real K from ENNReal.toReal_nonneg) _) hD hvol
  obtain ⟨y, hy, hcard⟩ := from_matrix hc hd hmax ht
  refine ⟨y, hy, ?_⟩
  exact le_trans (by exact_mod_cast hcard)
    (mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg _))

/-! ## Elementary transference -/

private def width (v : ZVec n) : ℕ := Finset.univ.sup fun i => (v i).natAbs

private theorem width_bound (v : ZVec n) (i : Fin n) : |v i| ≤ (width v : ℤ) := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast Finset.le_sup (f := fun i => (v i).natAbs) (Finset.mem_univ i)

private theorem width_lt {v : ZVec n} {r : ℤ} (hr : 0 < r) (h : ∀ i, |v i| < r) :
    (width v : ℤ) < r := by
  have hle : width v ≤ (r - 1).toNat := by
    apply Finset.sup_le
    intro i _
    have := h i
    rw [← Int.natCast_natAbs] at this
    omega
  omega

private theorem min_width (F : ZVec n →+ ZVec n) (hF : ∃ z, F z ≠ 0) :
    ∃ y k, 0 < F y k ∧ (∀ i, |F y i| ≤ F y k) ∧
      ∀ z, (∀ i, |F z i| < F y k) → F z = 0 := by
  classical
  have hex : ∃ w : ℕ, ∃ y, F y ≠ 0 ∧ width (F y) = w := by
    obtain ⟨z, hz⟩ := hF
    exact ⟨_, z, hz, rfl⟩
  obtain ⟨y, hy, he⟩ := Nat.find_spec hex
  have hw : (0 : ℤ) < width (F y) := by
    by_contra! hn
    apply hy
    funext i
    exact abs_nonpos_iff.mp ((width_bound (F y) i).trans hn)
  have hm (z) (hz : ∀ i, |F z i| < (width (F y) : ℤ)) : F z = 0 := by
    by_contra h
    have hle := Nat.find_min' hex (show ∃ u, F u ≠ 0 ∧ width (F u) = width (F z) from
      ⟨z, h, rfl⟩)
    have := width_lt hw hz
    omega
  obtain ⟨k, hk⟩ : ∃ k, |F y k| = (width (F y) : ℤ) := by
    by_contra! hn
    exact (lt_irrefl _) (width_lt hw fun i => lt_of_le_of_ne (width_bound _ _) (hn i))
  by_cases hp : 0 ≤ F y k
  · rw [abs_of_nonneg hp] at hk
    exact ⟨y, k, hk.symm ▸ hw, by rw [hk]; exact width_bound _, by rw [hk]; exact hm⟩
  · rw [abs_of_neg (not_le.mp hp)] at hk
    refine ⟨-y, k, ?_, ?_, ?_⟩
    · simpa [hk] using hw
    · intro i
      simpa [hk] using width_bound (F y) i
    · simpa [hk] using hm

private def eliminate (F : ZVec n →+ ZVec n) (y : ZVec n) (k : Fin n) :
    ZVec n →+ ZVec n where
  toFun z := F y k • F z - F z k • F y
  map_zero' := by simp
  map_add' a b := by
    simp only [map_add, Pi.add_apply, smul_add, add_smul]
    abel

private theorem eliminate_apply (F : ZVec n →+ ZVec n) (y z : ZVec n) (k i : Fin n) :
    eliminate F y k z i = F y k * F z i - F z k * F y i := rfl

private theorem separation (F : ZVec n →+ ZVec n) (y : ZVec n) (k : Fin n)
    (hp : 0 < F y k) (hbound : ∀ i, |F y i| ≤ F y k)
    (hmin : ∀ z, (∀ i, |F z i| < F y k) → F z = 0) (z : ZVec n)
    (hz : ∀ i, 2 * |eliminate F y k z i| < F y k ^ 2) :
    ∃ a : ℤ, F (z - a • y) = 0 := by
  let w := F y k
  let a := (F z k + w / 2) / w
  have ha : 2 * |F z k - a * w| ≤ w := by
    have he := Int.emod_add_mul_ediv (F z k + w / 2) w
    have hr := Int.emod_nonneg (F z k + w / 2) hp.ne'
    have hs := Int.emod_lt_of_pos (F z k + w / 2) hp
    rw [mul_comm] at he
    change (F z k + w / 2) % w + a * w = _ at he
    change 0 < w at hp
    change _ < w at hs
    rw [abs_eq_max_neg]
    dsimp only [w] at he hs hr hp ⊢; rw [max_def]; split <;> omega
  refine ⟨a, hmin _ ?_⟩
  intro i
  rw [map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * w by have : 0 < w := hp; omega)
  have he : w * (F z i - a * F y i) =
      eliminate F y k z i + (F z k - a * w) * F y i := by
    rw [eliminate_apply]; dsimp [w]; ring
  rw [mul_assoc, ← abs_of_pos (show 0 < w from hp), ← abs_mul, he]
  have hle := abs_add_le (eliminate F y k z i) ((F z k - a * w) * F y i)
  rw [abs_mul] at hle
  have hu := mul_le_mul ha (hbound i) (abs_nonneg _) hp.le
  dsimp [w] at *
  rw [abs_of_pos hp]
  nlinarith [hz i]

private noncomputable def pair (t : Fin n → ℝ) (z : ZVec n) : ℝ := ∑ i, t i * (z i : ℝ)

private theorem pair_sub (t : Fin n → ℝ) (z z' : ZVec n) :
    pair t (z - z') = pair t z - pair t z' := by
  simp [pair, mul_sub, Finset.sum_sub_distrib]

private theorem pair_smul (t : Fin n → ℝ) (a : ℤ) (z : ZVec n) :
    pair t (a • z) = (a : ℝ) * pair t z := by
  simp [pair, Finset.mul_sum, mul_left_comm]

private theorem combine_coeff (F : ZVec n →+ ZVec n) (y : ZVec n) (k : Fin n)
    (hp : 0 < F y k) (hb : ∀ i, |F y i| ≤ F y k)
    (r : ℝ) (u : Fin n → ℝ) :
    ∃ t : Fin n → ℝ,
      (∑ i, |t i|) ≤ |r| + 2 * (F y k : ℝ) * (∑ i, |u i|) ∧
      ∀ z, pair t (F z) = r * F z k + pair u (eliminate F y k z) := by
  let s := r - pair u (F y)
  let t (i : Fin n) := (if i = k then s else 0) + (F y k : ℝ) * u i
  refine ⟨t, ?_, ?_⟩
  · have hu : |pair u (F y)| ≤ (F y k : ℝ) * (∑ i, |u i|) := by
      rw [pair, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro i _
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb i) (abs_nonneg _)
    have hp' : (0 : ℝ) < F y k := by exact_mod_cast hp
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ =>
      abs_add_le (if i = k then s else 0) ((F y k : ℝ) * u i))
    refine hsum.trans ?_
    simp only [Finset.sum_add_distrib, abs_mul, abs_of_pos hp', ← Finset.mul_sum,
      apply_ite abs, abs_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hle := abs_sub (a := r) (b := pair u (F y))
    dsimp [s]; linarith
  · intro z
    have h : pair u (eliminate F y k z) =
        (F y k : ℝ) * pair u (F z) - (F z k : ℝ) * pair u (F y) := by
      exact (pair_sub u _ _).trans (by rw [pair_smul, pair_smul])
    rw [h]
    simp [pair, t, add_mul, Finset.sum_add_distrib, ite_mul, ← Finset.mul_sum, mul_assoc,
      s]
    ring

/-- An elementary exponential transference estimate. Each elimination step finds a
shortest nonzero image, rounds its prescribed value, and removes one coordinate. -/
private theorem transference (I : Finset (Fin n)) (F : ZVec n →+ ZVec n)
    (b : ZVec n →+ ℝ) (hk : ∀ z, F z = 0 → ∃ j : ℤ, b z = j)
    (hs : ∀ z i, i ∉ I → F z i = 0)
    (L : ℝ) (hL : 0 < L)
    (hl : ∀ z, F z ≠ 0 → ∃ i, L ≤ |(F z i : ℝ)|) :
    ∃ t : Fin n → ℝ, (∑ i, |t i|) * L ≤ 5 ^ I.card ∧
      ∀ z, ∃ j : ℤ, b z - pair t (F z) = j := by
  classical
  induction I using Finset.strongInductionOn generalizing F b L with
  | _ I ih =>
    by_cases hf : ∃ z, F z ≠ 0
    · obtain ⟨y, k, hp, hb, hm⟩ := min_width F hf
      let w := (F y k : ℝ)
      have hw : 0 < w := by dsimp [w]; exact_mod_cast hp
      have hwL : L ≤ w := by
        obtain ⟨i, hi⟩ := hl y (fun h => by simp [h] at hp)
        exact hi.trans (by dsimp [w]; exact_mod_cast hb i)
      have hki : k ∈ I := by
        by_contra h
        exact hp.ne' (hs y k h)
      let r := (b y - ⌊b y⌋) / w
      let b' : ZVec n →+ ℝ :=
        { toFun := fun z => b z - r * F z k
          map_zero' := by simp
          map_add' := by intro a c; simp; ring }
      have hbk (z) (hz : eliminate F y k z = 0) : ∃ j : ℤ, b' z = j := by
        obtain ⟨a, ha⟩ := separation F y k hp hb hm z (by
          intro i; rw [hz, Pi.zero_apply, abs_zero, mul_zero]; positivity)
        obtain ⟨j, hj⟩ := hk _ ha
        rw [map_sub, map_zsmul, zsmul_eq_mul] at hj
        rw [map_sub, map_zsmul, sub_eq_zero] at ha
        have hza : (F z k : ℝ) = a * w := by
          dsimp [w]
          rw [ha, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
        refine ⟨j + a * ⌊b y⌋, ?_⟩
        change b z - r * F z k = _
        rw [hza, Int.cast_add, Int.cast_mul, ← hj]
        unfold r; field_simp; ring
      have hs' (z i) (hi : i ∉ I.erase k) : eliminate F y k z i = 0 := by
        rw [eliminate_apply]
        by_cases hik : i = k
        · simp [hik, mul_comm]
        · have h : i ∉ I := fun h => hi (Finset.mem_erase.mpr ⟨hik, h⟩)
          simp [hs _ _ h]
      have hl' (z) (hz : eliminate F y k z ≠ 0) :
          ∃ i, w ^ 2 / 2 ≤ |(eliminate F y k z i : ℝ)| := by
        by_contra! h
        obtain ⟨a, ha⟩ := separation F y k hp hb hm z (by
          intro i
          have hi := h i
          dsimp [w] at hi
          exact_mod_cast (show 2 * |(eliminate F y k z i : ℝ)| < (F y k : ℝ) ^ 2 by linarith))
        rw [map_sub, map_zsmul, sub_eq_zero] at ha
        apply hz
        ext i
        simp [eliminate_apply, ha]; ring
      obtain ⟨u, hu, hu'⟩ := ih (I.erase k) (Finset.erase_ssubset hki)
        _ _ hbk hs' (w ^ 2 / 2) (by positivity) hl'
      obtain ⟨t, ht, ht'⟩ := combine_coeff F y k hp hb r u
      refine ⟨t, ?_, ?_⟩
      · have hr : |r| * w ≤ 1 := by
          unfold r
          rw [abs_div, abs_of_pos hw, div_mul_cancel₀ _ hw.ne',
            abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
          linarith [Int.lt_floor_add_one (b y)]
        have hc : I.card = (I.erase k).card + 1 := (Finset.card_erase_add_one hki).symm
        rw [hc, pow_succ]
        refine (mul_le_mul_of_nonneg_left hwL (by positivity : 0 ≤ ∑ i, |t i|)).trans ?_
        refine (mul_le_mul_of_nonneg_right ht hw.le).trans ?_
        change (|r| + 2 * w * _) * w ≤ _
        linarith [one_le_pow₀ (show (1 : ℝ) ≤ 5 by norm_num) (n := (I.erase k).card)]
      · intro z
        obtain ⟨j, hj⟩ := hu' z
        change b z - r * F z k - _ = _ at hj
        exact ⟨j, by rw [ht', ← sub_sub, hj]⟩
    · push Not at hf
      exact ⟨0, by simp, fun z => by simpa [pair] using hk z (hf z)⟩

/-! ## Discrete Brunn–Minkowski via level sets of fibers -/

open Finset

private theorem layers (S : Finset ℤ) (a : ℤ → ℕ) (m : ℕ) :
    ∑ j ∈ range m, (S.filter fun i => j < a i).card =
      ∑ i ∈ S, min m (a i) := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter, show (range m).filter (fun j => j < a i) = range (min m (a i)) by
    ext; simp, card_range]

/-- Normalize fiber sizes by their maxima, then apply Cauchy–Davenport to each level. -/
private theorem level_sum (S T U : Finset ℤ) (a b c : ℤ → ℕ)
    (ha : S.Nonempty) (hapos : ∀ i ∈ S, 0 < a i) (hbpos : ∀ j ∈ T, 0 < b j) (hb : T.Nonempty)
    {w : ℤ} (hw : w ≠ 0)
    {d : ℕ} (hd : 0 < d)
    (h : ∀ i ∈ S, ∀ j ∈ T, ∀ r ∈ ({0, w} : Finset ℤ),
      i + j + r ∈ U ∧ d ^ 2 * a i * b j ≤ c (i + j + r) ^ 2) :
    d ^ 2 * (∑ i ∈ S, a i) * (∑ j ∈ T, b j) * 4 ≤ (∑ k ∈ U, c k) ^ 2 := by
  obtain ⟨i₀, hi₀, hi⟩ := S.exists_max_image a ha
  obtain ⟨j₀, hj₀, hj⟩ := T.exists_max_image b hb
  let A := a i₀
  let B := b j₀
  let R := Real.sqrt (↑(A * B) : ℝ)
  let C (k : ℤ) := ⌊(c k : ℝ) * R / d⌋₊
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have he : R ^ 2 = (↑(A * B) : ℝ) := Real.sq_sqrt (by positivity)
  have hlev (l : ℕ) (hl : l ∈ range (A * B)) :
      (S.filter fun i => l < a i * B).card + (T.filter fun j => l < A * b j).card ≤
        (U.filter fun k => l < C k).card := by
    let X := S.filter fun i => l < a i * B
    let Y := T.filter fun j => l < A * b j
    let Z := ({0, w} : Finset ℤ)
    have hX : X.Nonempty := ⟨i₀, mem_filter.mpr ⟨hi₀, mem_range.mp hl⟩⟩
    have hY : Y.Nonempty := ⟨j₀, mem_filter.mpr ⟨hj₀, mem_range.mp hl⟩⟩
    have hZ : Z.Nonempty := ⟨w, by simp [Z]⟩
    have hz : Z.card = 2 := by simp [Z, hw.symm]
    have hsum : X.card + Y.card ≤ (X + Y + Z).card := by
      have h₁ := cauchy_davenport_of_isAddTorsionFree hX hY
      have h₂ := cauchy_davenport_of_isAddTorsionFree (hX.add hY) hZ
      omega
    refine hsum.trans (card_le_card ?_)
    intro k hk
    obtain ⟨u, hu, r, hr', rfl⟩ := mem_add.mp hk
    obtain ⟨i, hi', j, hj', rfl⟩ := mem_add.mp hu
    obtain ⟨hi', hia⟩ := mem_filter.mp hi'
    obtain ⟨hj', hjb⟩ := mem_filter.mp hj'
    obtain ⟨hku, hk⟩ := h i hi' j hj' r hr'
    refine mem_filter.mpr ⟨hku, ?_⟩
    change l + 1 ≤ ⌊_⌋₊
    apply Nat.le_floor
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < d)).mpr
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, he]
    have h1 : (l + 1) ^ 2 * d ^ 2 ≤ c (i + j + r) ^ 2 * (A * B) := by
      calc
        _ ≤ (a i * B) * (A * b j) * d ^ 2 := by rw [sq]; gcongr <;> omega
        _ = d ^ 2 * a i * b j * (A * B) := by ring
        _ ≤ _ := by gcongr
    exact_mod_cast h1
  have ht := sum_le_sum hlev
  rw [sum_add_distrib, layers _ (fun i => a i * B), layers _ (fun j => A * b j),
    layers _ C] at ht
  have hleft : (∑ i ∈ S, a i) * B + A * (∑ j ∈ T, b j) ≤ ∑ k ∈ U, C k := by
    rw [sum_mul, mul_sum]
    refine le_trans (b := _) ?_ (ht.trans (sum_le_sum fun _ _ => min_le_right _ _))
    exact add_le_add (sum_le_sum fun i his => le_min (Nat.mul_le_mul_right B (hi i his)) le_rfl)
      (sum_le_sum fun j hjt => le_min (Nat.mul_le_mul_left A (hj j hjt)) le_rfl)
  have hright : (↑(∑ k ∈ U, C k) : ℝ) * d ≤ (↑(∑ k ∈ U, c k) : ℝ) * R := by
    rw [Nat.cast_sum, Nat.cast_sum, sum_mul, sum_mul]
    exact sum_le_sum fun k _ => (le_div_iff₀ (by positivity : (0 : ℝ) < d)).mp
      (Nat.floor_le (by positivity))
  have hsq : (∑ k ∈ U, C k) ^ 2 * d ^ 2 ≤ (∑ k ∈ U, c k) ^ 2 * (A * B) := by
    have := pow_le_pow_left₀ (by positivity) hright 2
    rw [mul_pow, mul_pow, he] at this
    exact_mod_cast this
  have hab : 0 < A * B := Nat.mul_pos (hapos _ hi₀) (hbpos _ hj₀)
  apply le_of_mul_le_mul_right _ hab
  refine le_trans ?_ hsq
  have haux (x y : ℕ) : 4 * x * y ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg ((x : ℤ) - y)]
  calc
    _ = 4 * ((∑ i ∈ S, a i) * B) * (A * ∑ j ∈ T, b j) * d ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((haux _ _).trans (Nat.pow_le_pow_left hleft 2))

private def shifts (v : Fin n → ZVec n) (I : Finset (Fin n)) : Finset (ZVec n) :=
  I.powerset.image fun J => ∑ i ∈ J, v i

private theorem shift_mem (v : Fin n → ZVec n) (I : Finset (Fin n)) (k : Fin n) (hk : k ∉ I)
    (x : ZVec n) (hx : x ∈ shifts v I) (r : ZVec n) (hr : r ∈ ({0,v k} : Finset (ZVec n))) :
    x + r ∈ shifts v (insert k I) := by
  obtain ⟨J, hJ, rfl⟩ := mem_image.mp hx
  have hj := mem_powerset.mp hJ
  simp only [mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact mem_image.mpr ⟨J, mem_powerset.mpr (hj.trans (subset_insert _ _)), (add_zero _).symm⟩
  · exact mem_image.mpr ⟨insert k J, mem_powerset.mpr (insert_subset_insert k hj),
      by rw [sum_insert (fun h => hk (hj h)), add_comm]⟩

/-- A discrete Brunn–Minkowski inequality with one two-point summand per direction. -/
private theorem discrete_bm (v : Fin n → ZVec n) (I : Finset (Fin n))
    (hv : ∀ k ∈ I, ∃ f : ZVec n →+ ℤ, f (v k) ≠ 0 ∧ ∀ i ∈ I, i ≠ k → f (v i) = 0)
    (A B : Finset (ZVec n)) (ha : A.Nonempty) (hb : B.Nonempty) :
    (2 ^ I.card) ^ 2 * A.card * B.card ≤ (A + B + shifts v I).card ^ 2 := by
  classical
  induction I using Finset.induction_on generalizing A B with
  | empty =>
    have h0 : (0 : ZVec n) ∈ shifts v ∅ := by simp [shifts]
    have h1 : A.card ≤ (A + B + shifts v ∅).card :=
      (card_le_card_add_right hb).trans (card_le_card_add_right ⟨_, h0⟩)
    have h2 : B.card ≤ (A + B + shifts v ∅).card :=
      (card_le_card_add_left ha).trans (card_le_card_add_right ⟨_, h0⟩)
    simpa [sq] using Nat.mul_le_mul h1 h2
  | @insert k I hk ih =>
    obtain ⟨f, hfk, hf⟩ := hv k (mem_insert_self _ _)
    let C := A + B + shifts v (insert k I)
    let fiber (X : Finset (ZVec n)) (i : ℤ) := X.filter fun x => f x = i
    have mem (X : Finset (ZVec n)) (i : ℤ) (hi : i ∈ X.image f) : (fiber X i).Nonempty := by
      obtain ⟨x, hx, he⟩ := mem_image.mp hi
      exact ⟨x, mem_filter.mpr ⟨hx, he⟩⟩
    have cards (X : Finset (ZVec n)) : (∑ i ∈ X.image f, (fiber X i).card) = X.card :=
      (card_eq_sum_card_fiberwise (f := f) (fun x hx => mem_image_of_mem _ hx)).symm
    rw [card_insert_of_notMem hk, pow_succ 2 I.card, mul_pow]
    change _ ≤ C.card ^ 2
    rw [← cards A, ← cards B, ← cards C]
    refine le_trans (le_of_eq (by ring : _ =
      (2 ^ I.card) ^ 2 * (∑ i ∈ A.image f, (fiber A i).card) *
      (∑ i ∈ B.image f, (fiber B i).card) * 4)) ?_
    apply level_sum _ _ _ _ _ _ (ha.image _) (fun i hi => card_pos.mpr (mem A i hi))
      (fun j hj => card_pos.mpr (mem B j hj)) (hb.image _) hfk (by positivity)
    intro i hi j hj r hr
    obtain ⟨u, hu, hr'⟩ : ∃ u ∈ ({0,v k} : Finset (ZVec n)), f u = r := by
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact ⟨0, by simp, map_zero f⟩
      · exact ⟨_, by simp, rfl⟩
    have hvi : ∀ l ∈ I, ∃ g : ZVec n →+ ℤ, g (v l) ≠ 0 ∧ ∀ a ∈ I, a ≠ l → g (v a) = 0 := by
      intro l hl
      obtain ⟨g, hg, hg'⟩ := hv l (mem_insert_of_mem hl)
      exact ⟨g, hg, fun a ha => hg' a (mem_insert_of_mem ha)⟩
    have h0 := ih hvi _ _ (mem A i hi) (mem B j hj)
    have h1 : (fiber A i + fiber B j + shifts v I).card ≤ (fiber C (i + j + r)).card := by
      apply card_le_card_of_injOn (fun x => x + u) _ (add_left_injective u).injOn
      intro x hx
      obtain ⟨z, hz, p, hp, rfl⟩ := mem_add.mp hx
      obtain ⟨a, ha', b, hb', rfl⟩ := mem_add.mp hz
      obtain ⟨ha', hfa⟩ := mem_filter.mp ha'
      obtain ⟨hb', hfb⟩ := mem_filter.mp hb'
      have hfp : f p = 0 := by
        obtain ⟨J, hJ, rfl⟩ := mem_image.mp hp
        rw [map_sum]
        exact sum_eq_zero fun l hl => hf l
          (mem_insert_of_mem (mem_powerset.mp hJ hl)) (fun he => hk (he ▸ mem_powerset.mp hJ hl))
      refine mem_filter.mpr ⟨?_, by simp [map_add, hfa, hfb, hfp, hr']⟩
      dsimp only; rw [add_assoc (a + b)]
      exact mem_add.mpr ⟨_, mem_add.mpr ⟨_, ha', _, hb', rfl⟩, _,
        shift_mem v I k hk p hp u hu, rfl⟩
    have h2 := h0.trans (Nat.pow_le_pow_left h1 2)
    refine ⟨?_, h2⟩
    have hp := Nat.mul_pos (Nat.mul_pos (by positivity : 0 < (2 ^ I.card) ^ 2)
      (card_pos.mpr (mem A i hi))) (card_pos.mpr (mem B j hj))
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (fiber C (i + j + r)).card by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he] at h2
      simpa using hp.trans_le h2)
    exact mem_image.mpr ⟨x, mem_filter.mp hx⟩

/-! ## Short representatives in a central section -/

private theorem plus_mem {K : Set (E n)} (h : Convex ℝ K) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) {x u : E n} (hx : x ∈ a • K) (hu : u ∈ b • K) :
    x + u ∈ (a + b) • K := by
  rw [h.add_smul ha hb]
  exact Set.mem_add.mpr ⟨x, hx, u, hu, rfl⟩

private theorem dilate {K : Set (E n)} (h : Convex ℝ K) (h0 : 0 ∈ K) {a b : ℝ} (ha : 0 ≤ a)
    (hb : a ≤ b) {x : E n} (hx : x ∈ a • K) : x ∈ b • K := by
  have hz : (0 : E n) ∈ (b - a) • K := ⟨0, h0, smul_zero _⟩
  simpa using plus_mem h ha (sub_nonneg.mpr hb) hx hz

private theorem sum_mem {K : Set (E n)} (h : Convex ℝ K) (h0 : 0 ∈ K)
    (J : Finset (Fin n)) (v : Fin n → E n) (a : Fin n → ℝ)
    (ha : ∀ i ∈ J, 0 ≤ a i) (hv : ∀ i ∈ J, v i ∈ a i • K) :
    ∑ i ∈ J, v i ∈ (∑ i ∈ J, a i) • K := by
  induction J using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty]; exact ⟨0, h0, smul_zero _⟩
  | @insert k I hk ih =>
    rw [sum_insert hk, sum_insert hk]
    have ha' (i) (hi : i ∈ I) := ha i (mem_insert_of_mem hi)
    exact plus_mem h (ha k (mem_insert_self _ _)) (sum_nonneg ha')
      (hv k (mem_insert_self _ _)) (ih ha' (fun i hi => hv i (mem_insert_of_mem hi)))

private theorem sym_dilate {K : Set (E n)} (hs : ∀ x ∈ K, -x ∈ K) {a : ℝ} {x : E n}
    (hx : x ∈ a • K) : -x ∈ a • K := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact ⟨-u, hs _ hu, smul_neg _ _⟩

private theorem lincomb {K : Set (E n)} (h : Convex ℝ K) (h0 : 0 ∈ K)
    (hs : ∀ x ∈ K, -x ∈ K) (M : Matrix (Fin n) (Fin n) ℤ)
    (hm : ∀ i, pt (M i) ∈ K) (t : Fin n → ℝ) :
    ∑ i, t i • pt (M i) ∈ (∑ i, |t i|) • K := by
  refine sum_mem h h0 _ _ _ (fun _ _ => abs_nonneg _) ?_
  intro i _
  rcases le_total 0 (t i) with hi | hi
  · exact ⟨_, hm i, by rw [abs_of_nonneg hi]⟩
  · exact ⟨_, hs _ (hm i), by dsimp only; rw [abs_of_nonpos hi, neg_smul, smul_neg, neg_neg]⟩

/-- Small representatives of residue classes inside the shortest central section. -/
private theorem representatives {K : Set (E n)} (h : Convex ℝ K) (h0 : 0 ∈ K)
    (hs : ∀ x ∈ K, -x ∈ K) (M : Matrix (Fin n) (Fin n) ℤ) (hd : M.det ≠ 0)
    (hm : ∀ i, pt (M i) ∈ K)
    (F : ZVec n →+ ZVec n) (hF : ∀ z, F z = M *ᵥ z)
    (y : ZVec n) (k : Fin n) (hp : 0 < F y k)
    (hb : ∀ i, |F y i| ≤ F y k) (hmin : ∀ z, (∀ i, |F z i| < F y k) → F z = 0)
    (q : ℕ) (hq : 0 < q) (x : ZVec n) (hx : y ⬝ᵥ x = 0) :
    ∃ p : ZVec n, y ⬝ᵥ p = 0 ∧ pt (x - (q : ℤ) • p) ∈
      (4 * (q : ℝ) * 5 ^ n / (F y k : ℝ)) • K := by
  let w := (F y k : ℝ)
  have hw : 0 < w := by unfold w; exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  let b : ZVec n →+ ℝ :=
    { toFun := fun z => (↑(x ⬝ᵥ z) : ℝ) / q
      map_zero' := by simp
      map_add' := by intros; simp [dotProduct_add, add_div] }
  have ker (z) (hz : eliminate F y k z = 0) : ∃ j : ℤ, b z = j := by
    obtain ⟨a, ha⟩ := separation F y k hp hb hmin z (by
      intro i; rw [hz, Pi.zero_apply, abs_zero, mul_zero]; positivity)
    rw [hF, ← M.mulVec_zero] at ha
    have hinj := Matrix.mulVec_injective_iff.mpr (Matrix.linearIndependent_cols_of_det_ne_zero hd)
    have he := sub_eq_zero.mp (hinj ha)
    refine ⟨0, ?_⟩
    change (↑(x ⬝ᵥ z) : ℝ) / q = ↑(0 : ℤ)
    rw [he, dotProduct_smul, dotProduct_comm x y, hx]
    simp
  have hl (z) (hz : eliminate F y k z ≠ 0) :
      ∃ i, w ^ 2 / 2 ≤ |(eliminate F y k z i : ℝ)| := by
    by_contra! hlt
    obtain ⟨a, ha⟩ := separation F y k hp hb hmin z (by
      intro i
      have hi := hlt i
      dsimp [w] at hi
      exact_mod_cast (show 2 * |(eliminate F y k z i : ℝ)| < (F y k : ℝ) ^ 2 by linarith))
    rw [map_sub, map_zsmul, sub_eq_zero] at ha
    apply hz
    ext i
    simp [eliminate_apply, ha]; ring
  obtain ⟨u, hu, hu'⟩ := transference univ _ _ ker (by simp) (w ^ 2 / 2) (by positivity) hl
  obtain ⟨t, ht, ht'⟩ := combine_coeff F y k hp hb 0 u
  rw [abs_zero, zero_add] at ht
  have hty : pair t (F y) = 0 := by
    rw [ht', zero_mul, zero_add]
    simp [pair, eliminate_apply]
  choose p hp' using fun i => hu' (Pi.single i 1)
  have hcoord (i : Fin n) :
      ((x - (q : ℤ) • p) i : ℝ) = (q : ℝ) * ∑ j, t j * (M j i : ℝ) := by
    have hi := hp' i
    rw [← zero_add (pair u _), ← zero_mul (↑(F (Pi.single i 1) k) : ℝ), ← ht',
      hF, Matrix.mulVec_single_one] at hi
    change (↑(x ⬝ᵥ Pi.single i 1) : ℝ) / q - (∑ j, t j * (M j i : ℝ)) = ↑(p i) at hi
    rw [dotProduct_single, mul_one] at hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast]
    field_simp at hi
    linarith
  have hdif : pt (x - (q : ℤ) • p) = (q : ℝ) • ∑ j, t j • pt (M j) := by
    ext i
    simpa [pt] using hcoord i
  have horth : y ⬝ᵥ p = 0 := by
    have he : (↑((x - (q : ℤ) • p) ⬝ᵥ y) : ℝ) = (q : ℝ) * pair t (F y) := by
      rw [hF]
      simp only [dotProduct, Int.cast_sum, Int.cast_mul, hcoord, pair, mulVec, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact sum_comm
    rw [hty, mul_zero, Int.cast_eq_zero, sub_dotProduct, smul_dotProduct,
      dotProduct_comm x y, hx, zero_sub, neg_eq_zero, smul_eq_mul, mul_eq_zero,
      dotProduct_comm p y] at he
    exact he.resolve_left (by positivity)
  refine ⟨p, horth, ?_⟩
  rw [hdif]
  have hv : (q : ℝ) • ∑ j, t j • pt (M j) ∈ ((q : ℝ) * ∑ j, |t j|) • K := by
    obtain ⟨v, hv, he⟩ := lincomb h h0 hs M hm t
    exact ⟨v, hv, by dsimp only at he ⊢; rw [mul_smul, he]⟩
  refine dilate h h0 (by positivity) ?_ hv
  rw [card_univ, Fintype.card_fin] at hu
  apply (le_div_iff₀ hw).mpr
  change (∑ i, |t i|) ≤ 2 * w * _ at ht
  calc
    _ = (q : ℝ) * ((∑ i, |t i|) * w) := by ring
    _ ≤ (q : ℝ) * (4 * 5 ^ n) := by
      apply mul_le_mul_of_nonneg_left _ hq'.le
      linarith [mul_le_mul_of_nonneg_right ht hw.le]
    _ = _ := by ring

private theorem primitive (F : ZVec n →+ ZVec n)
    (y : ZVec n) (k : Fin n) (hp : 0 < F y k)
    (hb : ∀ i, |F y i| ≤ F y k) (hmin : ∀ z, (∀ i, |F z i| < F y k) → F z = 0) :
    ∃ j, (y j : ZMod 2) ≠ 0 := by
  by_contra! h
  choose z hz using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (y i) 2).mp (h i)
  have he : y = (2 : ℤ) • z := funext hz
  rw [he, map_zsmul] at hb hp hmin
  have h0 : F z = 0 := by
    apply hmin
    intro i
    have hi := hb i
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
      at hi hp ⊢
    omega
  simp [h0] at hp

/-- Modulo 2 the chosen directions, augmented by one standard basis vector,
form an invertible matrix. Its adjugate separates the directions. -/
private theorem directions (K : Set (E n)) (y : ZVec n) (j : Fin n) (hj : (y j : ZMod 2) ≠ 0)
    (δ : ℝ) (hr : ∀ x : ZVec n, y ⬝ᵥ x = 0 →
      ∃ p : ZVec n, y ⬝ᵥ p = 0 ∧ pt (x - (2 : ℤ) • p) ∈ δ • K) :
    ∃ v : Fin n → ZVec n, (∀ i, i ≠ j → pt (v i) ∈ δ • K ∧ y ⬝ᵥ v i = 0) ∧
      ∀ k, ∃ f : ZVec n →+ ℤ, f (v k) ≠ 0 ∧ ∀ i, i ≠ k → f (v i) = 0 := by
  let x (i : Fin n) : ZVec n := Pi.single i (y j) - Pi.single j (y i)
  have hx (i : Fin n) : y ⬝ᵥ x i = 0 := by
    rw [show x i = _ from rfl, dotProduct_sub, dotProduct_single, dotProduct_single]; ring
  choose p hp hp' using fun i => hr (x i) (hx i)
  let v (i : Fin n) : ZVec n :=
    if i = j then Pi.single j 1 else x i - (2 : ℤ) • p i
  refine ⟨v, ?_, ?_⟩
  · intro i hi
    unfold v
    rw [ite_eq_right hi]
    exact ⟨hp' i, by rw [dotProduct_sub, hx, dotProduct_smul, hp, smul_zero, sub_zero]⟩
  let V := Matrix.of v
  let W := (Int.castRingHom (ZMod 2)).mapMatrix V
  have hw (u : Fin n → ZMod 2) (i : Fin n) : (W *ᵥ u) i =
      if i = j then u j else (y j : ZMod 2) * u i - (y i : ZMod 2) * u j := by
    by_cases hi : i = j
    · subst i
      simp [mulVec, dotProduct, W, V, v, Pi.single_apply, ite_mul]
    · have htwo : (2 : ZMod 2) = 0 := by decide
      simp [mulVec, dotProduct, W, V, v, hi, x, Pi.single_apply, htwo, sub_mul, ite_mul,
        sum_sub_distrib]
  have hinj : Function.Injective W.mulVec := by
    intro a b he
    have hj' : a j = b j := by simpa [hw] using congrFun he j
    funext i
    by_cases hi : i = j
    · exact hi.symm ▸ hj'
    have he' := congrFun he i
    rw [hw, hw, ite_eq_right hi, ite_eq_right hi, hj'] at he'
    exact mul_left_cancel₀ hj (sub_left_injective he')
  have hd : V.det ≠ 0 := by
    have hn := ((Matrix.isUnit_iff_isUnit_det W).mp
      (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero
    intro hz
    apply hn
    rw [show W.det = _ from ((Int.castRingHom (ZMod 2)).map_det V).symm, hz, map_zero]
  intro k
  let f : ZVec n →+ ℤ :=
    { toFun := fun z => z ⬝ᵥ V.adjugate.col k
      map_zero' := zero_dotProduct _
      map_add' := fun a b => add_dotProduct _ _ _ }
  have hf (i) : f (v i) = V.det * (1 : Matrix (Fin n) (Fin n) ℤ) i k :=
    congrArg (fun A : Matrix (Fin n) (Fin n) ℤ => A i k) V.mul_adjugate
  exact ⟨f, by simpa [hf], fun i hi => by rw [hf, Matrix.one_apply_ne hi, mul_zero]⟩

private theorem pt_sub (u v : ZVec n) : pt (u - v) = pt u - pt v := by
  ext; simp [pt]

private theorem pt_add (u v : ZVec n) : pt (u + v) = pt u + pt v := by
  ext; simp [pt]

private theorem pt_mul (q : ℤ) (u : ZVec n) : pt (q • u) = (q : ℝ) • pt u := by
  ext; simp [pt]

/-! ## Iterated addition and division by residue classes -/

private theorem expand (K : Set (E n)) (h : Convex ℝ K) (h0 : 0 ∈ K)
    (hs : ∀ x ∈ K, -x ∈ K) (y : ZVec n) (j : Fin n)
    (δ : ℝ) (hδ : 0 ≤ δ) (v : Fin n → ZVec n)
    (hv : ∀ i, i ≠ j → pt (v i) ∈ δ • K ∧ y ⬝ᵥ v i = 0)
    (hv' : ∀ k, ∃ f : ZVec n →+ ℤ, f (v k) ≠ 0 ∧ ∀ i, i ≠ k → f (v i) = 0)
    (A : Finset (ZVec n)) (ha : A.Nonempty) (hA : ∀ x ∈ A, pt x ∈ K)
    (b : ℤ) (hB : ∀ x ∈ A, y ⬝ᵥ x = b) (l : ℕ) :
    ∃ T : Finset (ZVec n), A.card * (2 ^ l) ^ (n - 1) ≤ T.card ∧
      (∀ x ∈ T, pt x ∈ ((2 : ℝ) ^ l + (2 ^ l - 1) * (n : ℝ) * δ) • K) ∧
      (∀ x ∈ T, y ⬝ᵥ x = if l = 0 then b else 0) := by
  induction l with
  | zero => exact ⟨A, by simp, by simpa, by simpa⟩
  | succ l ih =>
    obtain ⟨T, ht, hT, hy⟩ := ih
    have hne : T.Nonempty := card_pos.mp
      ((Nat.mul_pos (card_pos.mpr ha) (by positivity)).trans_le ht)
    let I := univ.erase j
    have hI : I.card = n - 1 := by simp [I]
    let U := T + -T + shifts v I
    have hu : (2 ^ I.card) ^ 2 * T.card * T.card ≤ U.card ^ 2 := by
      have hh := discrete_bm v I (fun k _ => by
        obtain ⟨f, h1, h2⟩ := hv' k
        exact ⟨f, h1, fun i _ => h2 i⟩) T (-T) hne
        (by rw [← card_pos, card_neg]; exact card_pos.mpr hne)
      rwa [card_neg] at hh
    have hsft (p) (hp : p ∈ shifts v I) : pt p ∈ ((n : ℝ) * δ) • K ∧ y ⬝ᵥ p = 0 := by
      obtain ⟨J, hJ, rfl⟩ := mem_image.mp hp
      have hj (i) (hi : i ∈ J) : i ≠ j := (mem_erase.mp (mem_powerset.mp hJ hi)).1
      have hh := sum_mem h h0 J (fun i => pt (v i)) (fun _ => δ) (fun _ _ => hδ)
        (fun i hi => (hv i (hj i hi)).1)
      have he : pt (∑ i ∈ J, v i) = ∑ i ∈ J, pt (v i) := by
        ext; simp [pt]
      rw [sum_const, nsmul_eq_mul] at hh
      have hc : J.card ≤ n := by simpa using card_le_univ J
      rw [he, dotProduct_sum]
      exact ⟨dilate h h0 (by positivity) (by gcongr) hh,
        sum_eq_zero (fun i hi => (hv i (hj i hi)).2)⟩
    refine ⟨U, ?_, ?_, ?_⟩
    · have hh : T.card * 2 ^ (n - 1) ≤ U.card := by
        rw [hI] at hu
        apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
        exact le_trans (le_of_eq (by ring)) hu
      rw [pow_succ, mul_pow, ← mul_assoc]
      exact (Nat.mul_le_mul_right _ ht).trans hh
    · intro x hx
      obtain ⟨z, hz, p, hp, rfl⟩ := mem_add.mp hx
      obtain ⟨a, ha', b', hb', rfl⟩ := mem_add.mp hz
      obtain ⟨c, hc, rfl⟩ := mem_neg.mp hb'
      rw [← sub_eq_add_neg, pt_add, pt_sub, sub_eq_add_neg]
      have hh : 0 ≤ (2 : ℝ) ^ l + (2 ^ l - 1) * (n : ℝ) * δ := by
        have := sub_nonneg.mpr (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := l))
        positivity
      have hmem := plus_mem h hh hh (hT a ha') (sym_dilate hs (hT c hc))
      have hplus := plus_mem h (add_nonneg hh hh) (by positivity : 0 ≤ (n : ℝ) * δ)
        hmem (hsft p hp).1
      convert hplus using 2 <;> simp [sub_eq_add_neg]
      ring
    · intro x hx
      obtain ⟨z, hz, p, hp, rfl⟩ := mem_add.mp hx
      obtain ⟨a, ha', b', hb', rfl⟩ := mem_add.mp hz
      obtain ⟨c, hc, rfl⟩ := mem_neg.mp hb'
      rw [← sub_eq_add_neg, dotProduct_add, dotProduct_sub, hy a ha', hy c hc, (hsft p hp).2]
      simp

private def modq (q : ℕ) (x : ZVec n) (i : Fin n) : ZMod q := x i

private theorem divisible {q : ℕ} {x z : ZVec n} (he : modq q x = modq q z) :
    ∃ u : ZVec n, x - z = (q : ℤ) • u := by
  choose u hu using fun i => ((ZMod.intCast_eq_intCast_iff (z i) (x i) q).mp
    (congrFun he.symm i)).dvd
  exact ⟨u, funext hu⟩

private theorem compress (K : Set (E n)) (h : Convex ℝ K) (h0 : 0 ∈ K)
    (hs : ∀ x ∈ K, -x ∈ K) (S : Finset (ZVec n)) (hS : ∀ x, x ∈ S ↔ pt x ∈ K)
    (y : ZVec n) (T : Finset (ZVec n)) (b : ℤ) (hB : ∀ x ∈ T, y ⬝ᵥ x = b)
    (q : ℕ) (hq : 0 < q) (a r : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hsize : a + r ≤ (q : ℝ)) (hT : ∀ x ∈ T, pt x ∈ a • K)
    (hrep : ∀ x ∈ T, ∃ p : ZVec n, y ⬝ᵥ p = 0 ∧ pt (x - (q : ℤ) • p) ∈ r • K) :
    T.card ≤ (S.filter fun x => y ⬝ᵥ x = 0).card * q ^ n := by
  classical
  let _ : NeZero q := ⟨hq.ne'⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq'' : (0 : ℤ) < q := by exact_mod_cast hq
  rw [show q ^ n = (univ : Finset (Fin n → ZMod q)).card by simp [ZMod.card]]
  apply card_le_mul_card_image_of_maps_to (f := modq q) (fun _ _ => mem_univ _)
  intro c _
  let U := T.filter fun x => modq q x = c
  by_cases hne : U.Nonempty
  · obtain ⟨z, hz⟩ := hne
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    obtain ⟨p, hp, hp'⟩ := hrep _ hz
    let v := z - (q : ℤ) • p
    have hv : y ⬝ᵥ v = b := by
      rw [show v = _ from rfl, dotProduct_sub, dotProduct_smul, hp, smul_zero, sub_zero, hB _ hz]
    have hf (x) (hx : x ∈ U) : ∃ u, x - v = (q : ℤ) • u := by
      obtain ⟨u, hu⟩ := divisible ((mem_filter.mp hx).2.trans he.symm)
      exact ⟨u + p, by rw [smul_add, ← hu]; unfold v; abel⟩
    choose! f hf' using hf
    apply card_le_card_of_injOn f
    · intro x hx
      have ht := hT _ (mem_filter.mp hx).1
      have hh := dilate h h0 (add_nonneg ha hr) hsize
        (plus_mem h ha hr ht (sym_dilate hs hp'))
      change pt x + -pt v ∈ (q : ℝ) • K at hh
      rw [← sub_eq_add_neg, ← pt_sub, hf' x hx, pt_mul, Int.cast_natCast,
        Set.mem_smul_set_iff_inv_smul_mem₀ hq'.ne', inv_smul_smul₀ hq'.ne'] at hh
      refine mem_filter.mpr ⟨(hS _).2 hh, ?_⟩
      have he' := congrArg (fun u => y ⬝ᵥ u) (hf' x hx)
      rw [dotProduct_sub, hB _ (mem_filter.mp hx).1, hv, sub_self, dotProduct_smul,
        smul_eq_mul] at he'
      exact (mul_eq_zero.mp he'.symm).resolve_left hq''.ne'
    · intro x hx u hu he'
      exact sub_left_injective (show x - v = u - v by rw [hf' x hx, hf' u hu, he'])
  · rw [show T.filter (fun x => modq q x = c) = ∅ from not_nonempty_iff_eq_empty.mp hne]
    simp

private theorem expansion_ratio (hn : 2 ≤ n) {m a c : ℕ} (hm : n ≤ m) (hm' : m ≤ 2 * n)
    (hc : a * m ^ (n - 1) ≤ c * (m + 1) ^ n) :
    (a : ℝ) ≤ c * Real.exp 1 * (2 * (n : ℝ)) := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm'' : (n : ℝ) ≤ m := by exact_mod_cast hm
  have he : ((m : ℝ) + 1) ^ n ≤ Real.exp 1 * (m : ℝ) ^ n := by
    have haux : (m : ℝ) + 1 ≤ Real.exp (1 / (n : ℝ)) * m := by
      have hle : (1 : ℝ) ≤ (1 / n) * m := by
        rw [one_div, inv_mul_eq_div]
        exact (one_le_div hn').mpr hm''
      linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1 / (n : ℝ))) hp.le]
    have hpow := pow_le_pow_left₀ (by positivity) haux n
    rwa [mul_pow, ← Real.exp_nat_mul, mul_one_div, div_self hn'.ne'] at hpow
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (m : ℝ) ^ (n - 1))
  calc
    _ ≤ (c : ℝ) * ((m : ℝ) + 1) ^ n := by exact_mod_cast hc
    _ ≤ (c : ℝ) * (Real.exp 1 * (m : ℝ) ^ n) := by gcongr
    _ = (c : ℝ) * Real.exp 1 * m * (m : ℝ) ^ (n - 1) := by
      rw [← mul_assoc, mul_assoc _ (m : ℝ), ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    _ ≤ _ := by gcongr; exact_mod_cast hm'

private theorem dense_slice (hn : 2 ≤ n) (K : Set (E n)) (h : Convex ℝ K) (h0 : 0 ∈ K)
    (hs : ∀ x ∈ K, -x ∈ K) (S : Finset (ZVec n)) (hS : ∀ x, x ∈ S ↔ pt x ∈ K)
    (y : ZVec n) (j : Fin n) (hj : (y j : ZMod 2) ≠ 0) (w : ℝ)
    (hw : 128 * (n : ℝ) ^ 2 * 5 ^ n ≤ w)
    (hr : ∀ q : ℕ, 0 < q → ∀ x : ZVec n, y ⬝ᵥ x = 0 →
      ∃ p : ZVec n, y ⬝ᵥ p = 0 ∧ pt (x - (q : ℤ) • p) ∈ (4 * (q : ℝ) * 5 ^ n / w) • K)
    (A : Finset (ZVec n)) (ha : A.Nonempty) (hA : ∀ x ∈ A, pt x ∈ K)
    (b : ℤ) (hB : ∀ x ∈ A, y ⬝ᵥ x = b) :
    (A.card : ℝ) ≤ (S.filter fun x => y ⬝ᵥ x = 0).card * Real.exp 1 * (2 * (n : ℝ)) := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hw' : 0 < w := lt_of_lt_of_le (by positivity) hw
  let δ := 4 * (2 : ℝ) * 5 ^ n / w
  obtain ⟨v, hv, hv'⟩ := directions K y j hj δ (hr 2 (by decide))
  let l := Nat.log 2 n + 1
  let m := 2 ^ l
  have hm : n ≤ m := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hm' : m ≤ 2 * n := by
    unfold m l
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have hδ : 0 ≤ δ := by unfold δ; positivity
  obtain ⟨T, ht, hT, hy⟩ := expand K h h0 hs y j δ hδ v hv hv' A ha hA b hB l
  have hy' (x) (hx : x ∈ T) : y ⬝ᵥ x = 0 := by simpa [l] using hy x hx
  let a := (m : ℝ) + (m - 1 : ℝ) * n * δ
  have hmp : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have ha' : 0 ≤ a := by unfold a; have := sub_nonneg.mpr hmp; positivity
  have hT' (x) (hx : x ∈ T) : pt x ∈ a • K := by simpa [a, m] using hT x hx
  refine expansion_ratio hn hm hm' (ht.trans (compress K h h0 hs S hS y T 0 hy'
    (m + 1) (by omega) a _ ha' (by positivity) ?_ hT' (fun x hx =>
      hr _ (by omega) x (hy' x hx))))
  have hmn : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm'
  unfold a δ
  push_cast
  field_simp
  have hh : ((m : ℝ) - 1) * n * 8 + 4 * (m + 1 : ℝ) ≤ 128 * (n : ℝ) ^ 2 := by
    nlinarith
  linarith [mul_le_mul_of_nonneg_right hh (show (0 : ℝ) ≤ 5 ^ n by positivity)]

/-! ## Large volume and the final estimate -/

private theorem upper_width (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℤ) (hd : M.det ≠ 0)
    (F : ZVec n →+ ZVec n) (hF : ∀ z, F z = M *ᵥ z)
    (y : ZVec n) (k : Fin n) (hmin : ∀ z, (∀ i, |F z i| < F y k) → F z = 0)
    (r : ℝ) (hr : 1 ≤ r) (hD : (M.det.natAbs : ℝ) ≤ ((n : ℝ) * r) ^ n) :
    (F y k : ℝ) ≤ 3 * (n : ℝ) * r := by
  let t := ⌈2 * (n : ℝ) * r⌉₊
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have ht : 2 * (n : ℝ) * r ≤ t := Nat.le_ceil _
  have ht' : (t : ℝ) ≤ 3 * (n : ℝ) * r := by
    have : (t : ℝ) < 2 * (n : ℝ) * r + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hsize : M.det.natAbs * 2 ≤ t ^ n := by
    have h2 : (2 : ℝ) ≤ 2 ^ n := le_self_pow₀ (by norm_num) (by omega)
    have hh : (M.det.natAbs : ℝ) * 2 ≤ (t : ℝ) ^ n := by
      calc
        _ ≤ ((n : ℝ) * r) ^ n * 2 ^ n := by gcongr
        _ = (2 * (n : ℝ) * r) ^ n := by rw [← mul_pow]; ring
        _ ≤ _ := by gcongr
    exact_mod_cast hh
  obtain ⟨Y, hY, hy⟩ := short_forms hd (by decide) hsize
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by rw [hY]; decide : 1 < Y.card)
  refine le_trans ?_ ht'
  by_contra! hw
  have hw' : (t : ℤ) < F y k := by exact_mod_cast hw
  have he (z) (hz : z ∈ Y) : F z = 0 := hmin z fun i => by
    rw [hF]; exact (hy z hz i).trans_lt hw'
  apply hab
  apply Matrix.mulVec_injective_iff.mpr (Matrix.linearIndependent_cols_of_det_ne_zero hd)
  rw [← hF, ← hF, he a ha, he b hb]

private theorem large_volume (n : ℕ) (hn : 2 ≤ n) (K : Set (EuclideanSpace ℝ (Fin n)))
    (h : Convex ℝ K) (hc : IsCompact K) (hs : ∀ x ∈ K, -x ∈ K)
    (hspan : Submodule.span ℝ (K ∩ intLattice n) = ⊤)
    (r : ℝ) (hr : 10 ^ n ≤ r) (heq : (volume.real K) ^ ((1 : ℝ) / n) = r) :
    ∃ y : EuclideanSpace ℝ (Fin n), y ≠ 0 ∧
      ((K ∩ intLattice n).ncard : ℝ) ≤
        (257 + 14 * Real.exp 1) * (n : ℝ) ^ 3 * r *
          ((K ∩ centralHyperplane y ∩ intLattice n).ncard : ℝ) := by
  obtain ⟨M, hd, hm, hmax⟩ := max_matrix hc hspan
  have hn' : 0 < n := by omega
  have hn'' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hr' : 1 ≤ r := (one_le_pow₀ (show (1 : ℝ) ≤ 10 by norm_num)).trans hr
  let i : Fin n := ⟨0, hn'⟩
  have h0 : 0 ∈ K := by
    simpa using h (hm i) (hs _ (hm i)) (show (0 : ℝ) ≤ 1/2 by norm_num)
      (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hD : (M.det.natAbs : ℝ) ≤ ((n : ℝ) * r) ^ n := by
    rw [← heq, mul_pow, one_div, Real.rpow_inv_natCast_pow
      (show 0 ≤ volume.real K from ENNReal.toReal_nonneg) hn'.ne']
    exact volume_bound hn' h hc h0 M hm
  let F := M.mulVecLin.toAddMonoidHom
  have hF (z) : F z = M *ᵥ z := rfl
  have hinj : Function.Injective F :=
    Matrix.mulVec_injective_iff.mpr (Matrix.linearIndependent_cols_of_det_ne_zero hd)
  have hne : ∃ z, F z ≠ 0 := by
    refine ⟨Pi.single i 1, fun he => ?_⟩
    have h1 := congrFun (hinj (he.trans (map_zero F).symm)) i
    simp at h1
  obtain ⟨y, k, hp, hb, hmin⟩ := min_width F hne
  have hw := upper_width hn M hd F hF y k hmin r hr' hD
  have hy : y ≠ 0 := fun hy => by simp [hy] at hp
  let S := (finite_points hc).toFinset
  have hS (x) : x ∈ S ↔ pt x ∈ K := Set.Finite.mem_toFinset _
  obtain ⟨hs1, hs2⟩ := transfer S hS y
  refine ⟨pt y, fun he => hy (pt_injective (he.trans (by ext; simp [pt]))), ?_⟩
  rw [hs1, hs2]
  let D := (S.filter fun x => y ⬝ᵥ x = 0).card
  let w := (F y k).toNat
  have hw' : (w : ℤ) = F y k := Int.toNat_of_nonneg hp.le
  have hw'' : (w : ℝ) = F y k := by exact_mod_cast hw'
  let V := Finset.Icc (-(↑(n * w) : ℤ)) ↑(n * w)
  have hv : V.card = 2 * (n * w) + 1 := by rw [Int.card_Icc]; omega
  let f (x : ZVec n) := y ⬝ᵥ x
  have hv' (x) (hx : x ∈ S) : f x ∈ V :=
    mem_Icc.mpr (abs_le.mp (pairing_bound hd (hmax _ ((hS x).1 hx)) (y := y)
      (t := w) (fun j => by rw [hw', ← hF]; exact hb j)))
  obtain ⟨b, _, hbig⟩ := V.exists_max_image (fun b => (S.filter fun x => f x = b).card)
    (card_pos.mp (by rw [hv]; omega))
  let A := S.filter fun x => f x = b
  have hcount : S.card ≤ A.card * (2 * (n * w) + 1) :=
    (card_le_mul_card_image_of_maps_to hv' A.card hbig).trans_eq (by rw [hv])
  have hcount' : (S.card : ℝ) ≤ A.card * (2 * ((n : ℝ) * F y k) + 1) := by
    rw [← hw'']; exact_mod_cast hcount
  have ha : A.Nonempty := by
    have hs' : S.Nonempty := ⟨M i, (hS _).2 (hm i)⟩
    exact card_pos.mp (Nat.pos_of_mul_pos_right ((card_pos.mpr hs').trans_le hcount))
  have hA (x) (hx : x ∈ A) := (hS _).1 (mem_filter.mp hx).1
  have hB (x) (hx : x ∈ A) : y ⬝ᵥ x = b := (mem_filter.mp hx).2
  have hwp : (0 : ℝ) < F y k := by exact_mod_cast hp
  refine hcount'.trans ?_
  by_cases hdense : 128 * (n : ℝ) ^ 2 * 5 ^ n ≤ (F y k : ℝ)
  · obtain ⟨j, hj⟩ := primitive F y k hp hb hmin
    have ha' := dense_slice hn K h h0 hs S hS y j hj _ hdense
      (representatives h h0 hs M hd hm F hF y k hp hb hmin) A ha hA b hB
    have hu : 2 * ((n : ℝ) * F y k) + 1 ≤ 7 * (n : ℝ) ^ 2 * r := by
      have haux : 1 ≤ (n : ℝ) ^ 2 * r := one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by linarith)) hr'
      nlinarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg n)]
    calc
      _ ≤ ((D : ℝ) * Real.exp 1 * (2 * (n : ℝ))) * (7 * (n : ℝ) ^ 2 * r) :=
        mul_le_mul ha' hu (by positivity) (by positivity)
      _ = (14 * Real.exp 1) * (n : ℝ) ^ 3 * r * D := by ring
      _ ≤ _ := by gcongr; linarith
  · have hpar : A.card ≤ D * 2 ^ n :=
      compress K h h0 hs S hS y A b hB 2 (by decide) 1 1 (by norm_num) (by norm_num)
        (by norm_num) (fun x hx => by simpa using hA x hx)
        (fun x hx => ⟨0, by simp, by simpa using hA x hx⟩)
    have hu : 2 * ((n : ℝ) * F y k) + 1 ≤ 257 * (n : ℝ) ^ 3 * 5 ^ n := by
      have haux : 1 ≤ (n : ℝ) ^ 3 * 5 ^ n := one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by linarith)) (one_le_pow₀ (by norm_num))
      linarith [mul_le_mul_of_nonneg_left (not_le.mp hdense).le (Nat.cast_nonneg n)]
    calc
      _ ≤ ((D : ℝ) * 2 ^ n) * (257 * (n : ℝ) ^ 3 * 5 ^ n) :=
        mul_le_mul (by exact_mod_cast hpar) hu (by positivity) (by positivity)
      _ = 257 * (n : ℝ) ^ 3 * 10 ^ n * D := by
        rw [show (10 : ℝ) = 2 * 5 by norm_num, mul_pow]; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
/-- **Unconditional polynomial upper bound (Freyer–Henk, 2024).**
There exists an absolute constant $C > 0$ such that for every dimension $n \ge 2$ and every
compact, convex, origin-symmetric set $K \subset \mathbb{R}^n$ whose integer lattice points
$K \cap \mathbb{Z}^n$ span $\mathbb{R}^n$, there exists a nonzero vector $y \in \mathbb{R}^n$
such that
$$|K \cap \mathbb{Z}^n| \le C n^3 (\log n)^2 \operatorname{vol}_n(K)^{1/n}
  |K \cap y^\perp \cap \mathbb{Z}^n|.$$ -/
theorem koldobsky_discrete_slicing_freyer_henk :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (K : Set (EuclideanSpace ℝ (Fin n))),
        Convex ℝ K → IsCompact K → (∀ x ∈ K, -x ∈ K) →
        Submodule.span ℝ (K ∩ intLattice n) = ⊤ →
        ∃ y : EuclideanSpace ℝ (Fin n), y ≠ 0 ∧
          ((K ∩ intLattice n).ncard : ℝ) ≤
            C * (n : ℝ) ^ 3 * (Real.log n) ^ 2 * (volume.real K) ^ ((1 : ℝ) / n) *
              ((K ∩ centralHyperplane y ∩ intLattice n).ncard : ℝ) := by
  let B := 154800 + (257 + 14 * Real.exp 1)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B / (Real.log 2) ^ 2, by positivity, ?_⟩
  intro n hn K h hc hs hspan
  let r := (volume.real K) ^ ((1 : ℝ) / n)
  have hr : 0 ≤ r := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hlogn : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hfactor : B * (n : ℝ) ^ 3 ≤ B / (Real.log 2) ^ 2 * (n : ℝ) ^ 3 * (Real.log n) ^ 2 := by
    calc
      _ = B / (Real.log 2) ^ 2 * (n : ℝ) ^ 3 * (Real.log 2) ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  rcases le_total r (10 ^ n) with hsmall | hlarge
  · obtain ⟨y, hy, hy'⟩ := bounded_volume n hn K h hc hs hspan hsmall
    refine ⟨y, hy, hy'.trans ?_⟩
    have hle : 154800 ≤ B := le_add_of_nonneg_right (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hle (by positivity)).trans
        hfactor) hr) (by positivity)
  · obtain ⟨y, hy, hy'⟩ := large_volume n hn K h hc hs hspan r hlarge rfl
    refine ⟨y, hy, hy'.trans ?_⟩
    have hle : 257 + 14 * Real.exp 1 ≤ B := le_add_of_nonneg_left (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hle (by positivity)).trans
        hfactor) hr) (by positivity)

end KoldobskyUpper

module

public import Chord

/-!
# Uniform coverings at comparable chord scales

Compactness of the parameter space of axis and rescaled chord gives
a uniform covering count without a Riemannian volume formula.
-/

@[expose] public section

open MeasureTheory Pointwise Set Topology Green78Compact Rotation Green78Caps Real

namespace Green78Cover

attribute [local instance] soTopologicalGroup soSecondCountable Rotation.soCompact

def ball (r : ℝ) : Set SO3 := {a | chord a ≤ r}

def Covered {G : Type*} [Group G] (N : ℕ) (A B : Set G) : Prop :=
  ∃ F : Finset G, F.card ≤ N ∧ A ⊆ (F : Set G)*B

section
variable {G : Type*} [Group G] {A B C : Set G} {M N : ℕ}

lemma Covered.mono (h : Covered N A B) (hM : N ≤ M) : Covered M A B := by
  obtain ⟨F,hf,ha⟩ := h
  exact ⟨F,hf.trans hM,ha⟩

lemma Covered.restrict (h : Covered N B C) (ha : A ⊆ B) : Covered N A C := by
  obtain ⟨F,hf,hb⟩ := h
  exact ⟨F,hf,ha.trans hb⟩

lemma Covered.enlarge (h : Covered N A B) (hb : B ⊆ C) : Covered N A C := by
  obtain ⟨F,hf,ha⟩ := h
  exact ⟨F,hf,ha.trans (mul_subset_mul_left hb)⟩

lemma Covered.of_subset (ha : A ⊆ B) : Covered 1 A B := by
  refine ⟨{1},by simp,?_⟩
  simpa only [Finset.coe_singleton,show ({1} : Set G) = 1 from rfl,one_mul] using ha

lemma Covered.trans (h : Covered N A B) (h' : Covered M B C) : Covered (N*M) A C := by
  classical
  obtain ⟨F,hf,ha⟩ := h
  obtain ⟨D,hd,hb⟩ := h'
  refine ⟨F*D,Finset.card_mul_le.trans (Nat.mul_le_mul hf hd),?_⟩
  rw [Finset.coe_mul,mul_assoc]
  exact ha.trans (mul_subset_mul_left hb)

lemma Covered.mul (h : Covered N A B) (C : Set G) : Covered N (A*C) (B*C) := by
  obtain ⟨F,hf,ha⟩ := h
  exact ⟨F,hf,by rw [← mul_assoc]; exact mul_subset_mul_right ha⟩

lemma Approximate.covers (h : Approximate A N) (n : ℕ) : Covered (N^n) (A^(n+1)) A := by
  induction n with
  | zero => simpa using Covered.of_subset (Subset.refl A)
  | succ n ih =>
    rw [pow_succ N,pow_succ A (n+1)]
    exact (ih.mul A).trans h.2.2

end

lemma Covered.mass {A B : Set SO3} {N : ℕ} (h : Covered N A B) (μ : Measure SO3)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] : μ.real A ≤ N * μ.real B := by
  obtain ⟨F,hf,ha⟩ := h
  have he : A ⊆ ⋃ x ∈ F, x • B := by
    intro a hx
    obtain ⟨x,hx',y,hy,rfl⟩ := mem_mul.mp (ha hx)
    exact mem_iUnion₂.mpr ⟨x,hx',mem_smul_set.mpr ⟨y,hy,rfl⟩⟩
  refine (measureReal_mono he (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  simp only [real_smul,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf) measureReal_nonneg

lemma chord_triangle (a b c : SO3) :
    chord (a⁻¹*c) ≤ chord (a⁻¹*b) + chord (b⁻¹*c) := by
  simpa only [mul_assoc,mul_inv_cancel_left] using chord_mul (a⁻¹*b) (b⁻¹*c)

lemma chord_symm (a b : SO3) : chord (a⁻¹*b) = chord (b⁻¹*a) := by
  rw [← chord_inv,mul_inv_rev,inv_inv]

lemma ball_mono {r s : ℝ} (h : r ≤ s) : ball r ⊆ ball s := fun _ hx => le_trans hx h

lemma ball_compact (r : ℝ) : IsCompact (ball r) :=
  (isClosed_le chord_cont continuous_const).isCompact

lemma ball_global {r : ℝ} (hr : 0 < r) : ∃ N : ℕ, Covered N univ (ball r) := by
  let U := fun x : SO3 => {y | chord (x⁻¹*y) < r}
  have hn (x : SO3) (_ : x ∈ univ) : U x ∈ 𝓝 x := by
    apply (isOpen_lt (chord_cont.comp (continuous_const.mul continuous_id)) continuous_const).mem_nhds
    change chord (x⁻¹*x) < _
    rw [inv_mul_cancel,(chord_zero _).mpr rfl]
    exact hr
  obtain ⟨F,_,hf⟩ := isCompact_univ.elim_nhds_subcover U hn
  refine ⟨F.card,F,le_rfl,fun x hx => ?_⟩
  obtain ⟨a,ha,he⟩ := mem_iUnion₂.mp (hf hx)
  exact mem_mul.mpr ⟨a,ha,a⁻¹*x,(show chord (a⁻¹*x) < r from he).le,mul_inv_cancel_left _ _⟩

lemma chord_radius (g : SO3) {s t : ℝ} (hs : s ∈ Icc 0 (π/2))
    (ht : t ∈ Icc 0 (π/2)) (hs' : sin s ≤ 1/2) (ht' : sin t ≤ 1/2) :
    chord ((rot g s)⁻¹ * rot g t) ≤ 2 * |sin t - sin s| := by
  have he : (rot g s)⁻¹ * rot g t = rot g (t-s) := by
    rw [rot_inv,rot,rot,rot]
    simp only [mul_assoc,inv_mul_cancel_left]
    rw [← mul_assoc (Z _),← Z_add,show 2*(-s)+2*t = 2*(t-s) by ring]
  rw [he,chord_rot]
  have hle : 1 ≤ cos s+cos t := by linarith [cos_half hs hs',cos_half ht ht']
  have he' : sin (t-s)*(cos s+cos t) = (sin t-sin s)*(1+cos (t-s)) := by
    rw [sin_sub,cos_sub]
    linear_combination sin t * sin_sq_add_cos_sq s - sin s * sin_sq_add_cos_sq t
  refine (le_mul_of_one_le_right (abs_nonneg (sin (t-s))) hle).trans ?_
  rw [← abs_of_nonneg (show 0 ≤ cos s + cos t by linarith),← abs_mul,he',abs_mul,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [neg_one_le_cos (t-s)],
    by linarith [cos_le_one (t-s)]⟩) (abs_nonneg _)

lemma ball_scale (Q : ℝ) :
    ∃ N : ℕ, ∀ r s : ℝ, 0 < r → 0 < s → s ≤ 1/2 → s ≤ Q*r →
      Covered N (ball s) (ball r) := by
  classical
  let P : Set (SO3 × ℝ) := univ ×ˢ Icc 0 1
  let U := fun p : SO3 × ℝ => {q : SO3 × ℝ |
    8*(1-z (p.1⁻¹*q.1))*Q^2 < 1 ∧ 4*|q.2-p.2| * Q < 1}
  have hn (p : SO3 × ℝ) (_ : p ∈ P) : U p ∈ 𝓝 p := by
    have hc : Continuous (fun q : SO3 × ℝ => z (p.1⁻¹*q.1)) :=
      cont_z.comp (continuous_const.mul continuous_fst)
    have ho : IsOpen (U p) := (isOpen_lt ((continuous_const.mul
      (continuous_const.sub hc)).mul continuous_const) continuous_const).inter
      (isOpen_lt ((continuous_const.mul (continuous_snd.sub continuous_const).abs).mul
        continuous_const) continuous_const)
    exact ho.mem_nhds (by simp [U,show z 1 = 1 from rfl])
  obtain ⟨F,hF,hcov⟩ := (isCompact_univ.prod isCompact_Icc : IsCompact P).elim_nhds_subcover U hn
  refine ⟨F.card,fun r s hr hs hs' hq' => ?_⟩
  let f := fun p : SO3 × ℝ => rot p.1 (arcsin (p.2*s))
  refine ⟨F.image f,Finset.card_image_le,fun a ha => ?_⟩
  obtain ⟨g,t,ht,rfl⟩ := walk a
  change chord (rot g t) ≤ s at ha
  rw [chord_principal _ ht] at ha
  have hpos := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos])
  have hmem : (g,sin t/s) ∈ P := ⟨trivial,div_nonneg hpos hs.le,(div_le_one hs).mpr ha⟩
  obtain ⟨p,hp,hp'⟩ := mem_iUnion₂.mp (hcov hmem)
  have hz : 8*(1-z (p.1⁻¹*g))*Q^2 < 1 := hp'.1
  have hd : 4*|sin t/s-p.2| * Q < 1 := hp'.2
  have hpu : p.2 ∈ Icc 0 1 := (hF p hp).2
  have hp₀ := mul_nonneg hpu.1 hs.le
  have hp₁ := mul_le_of_le_one_left hs.le hpu.2
  let u := arcsin (p.2*s)
  have hu : u ∈ Icc 0 (π/2) := ⟨arcsin_nonneg.mpr hp₀,arcsin_le_pi_div_two _⟩
  have he : sin u = p.2*s := sin_arcsin (by linarith) (by linarith)
  refine mem_mul.mpr ⟨f p,Finset.mem_image_of_mem _ hp,(f p)⁻¹*rot g t,?_,mul_inv_cancel_left _ _⟩
  change chord ((rot p.1 u)⁻¹ * rot g t) ≤ r
  refine (chord_triangle _ (rot p.1 t) _).trans ?_
  have hlo : chord ((rot p.1 u)⁻¹ * rot p.1 t) ≤ r/2 := by
    refine (chord_radius _ hu ht (by linarith) (by linarith)).trans ?_
    rw [he,show sin t-p.2*s = (sin t/s-p.2)*s by field_simp,abs_mul,abs_of_pos hs]
    linarith [mul_le_mul_of_nonneg_left hq' (abs_nonneg (sin t/s-p.2)),
      mul_lt_mul_of_pos_right hd hr]
  have hup : chord ((rot p.1 t)⁻¹ * rot g t) ≤ r/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (chord_shift _ _ _).trans ?_
    have hu' := mul_self_le_mul_self hpos (ha.trans hq')
    linarith [mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr (z_mem (p.1⁻¹*g)).2),
      mul_lt_mul_of_pos_right hz (sq_pos_of_pos hr)]
  linarith

end Green78Cover

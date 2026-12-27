module

public import DoubleCoset
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Separation.Connected

/-!
# Infinite closed subgroups and the axis of rotation

This addresses the subgroup geometry in Machado, arXiv:2401.14062, §4.
We find a circle inside any infinite closed subgroup of SO(3), then use
the product of two double cosets to classify the connected case.
-/

@[expose] public section

open MeasureTheory Pointwise Topology Filter Set Real Green78Compact Rotation Matrix

namespace Green78Caps

attribute [local instance] soTopologicalGroup soSecondCountable Rotation.soCompact Rotation.soConnected

/-- Every rotation has a real fixed direction. -/
lemma fixed_vector (a : SO3) :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ a.val *ᵥ v = v := by
  have hd := (mem_specialOrthogonalGroup_iff.mp a.prop).2
  have he := (mem_orthogonalGroup_iff _ _).mp (mem_specialOrthogonalGroup_iff.mp a.prop).1
  have h : a.val * (a.val - 1)ᵀ = -(a.val - 1) := by
    rw [transpose_sub, transpose_one,mul_sub,he,mul_one,neg_sub]
  have hs := congrArg Matrix.det h
  rw [det_mul,det_transpose,det_neg,hd] at hs
  norm_num at hs
  obtain ⟨v,hv,heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (show (a.val - 1).det = 0 by linarith)
  rw [sub_mulVec,one_mulVec,sub_eq_zero] at heq
  exact ⟨v,hv,heq⟩

lemma unit_column {v : Fin 3 → ℝ} (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    ∃ g : SO3, ∀ i, g.val i 2 = v i := by
  let w : ℂ := ⟨v 0,v 1⟩
  have hn : v 2 ^ 2 + ‖w‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change v 2 ^ 2 + (v 0 * v 0 + v 1 * v 1) = 1
    linarith
  obtain ⟨b,hc,hs⟩ := unit_angle hn
  refine ⟨Z w.arg * Y b,?_⟩
  intro i
  fin_cases i
  · simp [Z,Y,hs,mul_comm]; rfl
  · simp [Z,Y,hs,mul_comm]; rfl
  · simp [Z,Y,hc]

lemma axis_angle (a : SO3) : ∃ g t, a = g * Z t * g⁻¹ := by
  obtain ⟨v,hv,he⟩ := fixed_vector a
  let r := √(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
  have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    by_contra! h
    apply hv
    ext i
    have h0 : v 0 = 0 := by apply sq_eq_zero_iff.mp; nlinarith
    have h1 : v 1 = 0 := by apply sq_eq_zero_iff.mp; nlinarith
    have h2 : v 2 = 0 := by apply sq_eq_zero_iff.mp; nlinarith
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hr : r ≠ 0 := (sqrt_pos_of_pos hpos).ne'
  have hs : r ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := sq_sqrt hpos.le
  let w := r⁻¹ • v
  have hew : a.val *ᵥ w = w := by unfold w; rw [mulVec_smul,he]
  obtain ⟨g,hg⟩ := unit_column (v := w) (by
    simp only [w, Pi.smul_apply, smul_eq_mul]
    field_simp
    linarith)
  have hcol (i : Fin 3) : (a*g).val i 2 = g.val i 2 := by
    change (a.val * g.val) i 2 = _
    simp only [Matrix.mul_apply, hg]
    exact congrFun hew i
  have hfix (i : Fin 3) :
      (g⁻¹ * (a*g)).val i 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 := by
    have h' : (g⁻¹ * (a*g)).val i 2 = (g⁻¹*g).val i 2 := by
      change ((g⁻¹).val * (a*g).val) i 2 = ((g⁻¹).val * g.val) i 2
      simp only [Matrix.mul_apply,hcol]
    rw [h', inv_mul_cancel]
    rfl
  obtain ⟨t,ht⟩ := stab (g⁻¹ * (a*g)) (by simpa using hfix 0)
    (by simpa using hfix 1) (by simpa using hfix 2)
  exact ⟨g,t,eq_mul_inv_iff_mul_eq.mpr (inv_mul_eq_iff_eq_mul.mp ht)⟩

lemma principal_angle {a : SO3} (ha : a ≠ 1) :
    ∃ g t, t ∈ Ioc 0 π ∧ a = g * Z t * g⁻¹ := by
  obtain ⟨g,v,h⟩ := axis_angle a
  obtain ⟨u,hu,he,_⟩ := Rotation.period v
  rw [he] at h
  by_cases hs : u ≤ π
  · refine ⟨g,u,⟨lt_of_le_of_ne hu.1 ?_,hs⟩,h⟩
    intro hz
    simp [← hz,Z_zero] at h
    exact ha h
  have he' : Z (-(2*π-u)) = Z u := by
    apply Subtype.ext
    simp [show -(2*π-u) = u - 2*π by ring,Z]
  have h' : a = (g*Y π)*Z (2*π-u)*(g*Y π)⁻¹ := by
    rw [h,← he',← Rotation.reverse]
    simp only [_root_.mul_inv_rev,mul_assoc]
  refine ⟨_,_,⟨lt_of_le_of_ne (sub_nonneg.mpr hu.2) ?_,by linarith⟩,h'⟩
  intro hz
  simp [← hz,Z_zero] at h'
  exact ha h'

lemma small_rotations (H : Subgroup SO3) (hi : (H : Set SO3).Infinite) :
    ∃ a : ℕ → SO3, (∀ n, a n ∈ H ∧ a n ≠ 1) ∧ Tendsto a atTop (𝓝 1) := by
  let i := hi.natEmbedding _
  let x : ℕ → SO3 := fun n => i n
  obtain ⟨g,_,φ,hφ,hg⟩ := isCompact_univ.tendsto_subseq (x := x) (fun n => mem_univ _)
  refine ⟨fun n => (x (φ n))⁻¹ * x (φ (n+1)), ?_, ?_⟩
  · intro n
    refine ⟨H.mul_mem (H.inv_mem (i _).property) (i _).property, ?_⟩
    intro he
    have he' := inv_mul_eq_one.mp he
    exact (hφ (Nat.lt_succ_self n)).ne (i.injective (Subtype.ext he'))
  · have hh := hg.inv.mul (hg.comp (tendsto_add_atTop_nat 1))
    rw [inv_mul_cancel] at hh
    exact hh

lemma shrinking_angles (H : Subgroup SO3) (hi : (H : Set SO3).Infinite) :
    ∃ (g : SO3) (k : ℕ → SO3) (t : ℕ → ℝ), Tendsto k atTop (𝓝 g) ∧
      Tendsto t atTop (𝓝 0) ∧ ∀ n, 0 < t n ∧ k n * Z (t n) * (k n)⁻¹ ∈ H := by
  obtain ⟨a,ha,hlim⟩ := small_rotations H hi
  choose k t hks hk using fun n => principal_angle (ha n).2
  obtain ⟨⟨g,u⟩,⟨_,hu⟩,φ,hφ,h⟩ :=
    (isCompact_univ.prod (isCompact_Icc (a := 0) (b := π))).tendsto_subseq
      (x := fun n => (k n,t n)) (fun n => ⟨mem_univ _,Ioc_subset_Icc_self (hks n)⟩)
  have h₁ : Tendsto (k ∘ φ) atTop (𝓝 g) := (continuous_fst.tendsto _).comp h
  have h₂ : Tendsto (t ∘ φ) atTop (𝓝 u) := (continuous_snd.tendsto _).comp h
  have h₃ : Tendsto (a ∘ φ) atTop (𝓝 (g * Z u * g⁻¹)) := by
    have he : a ∘ φ = fun n => k (φ n) * Z (t (φ n)) * (k (φ n))⁻¹ := funext fun n => hk _
    rw [he]
    exact (h₁.mul ((Z_cont.tendsto u).comp h₂)).mul h₁.inv
  have he := tendsto_nhds_unique h₃ (hlim.comp hφ.tendsto_atTop)
  have hz : Z u = 1 := by
    have he' := mul_inv_eq_one.mp he
    exact mul_left_cancel (he'.trans (mul_one g).symm)
  have hc : cos u = 1 := by
    have hh := congrArg (fun x : SO3 => x.val 0 0) hz
    exact hh
  have hu' : u = 0 := strictAntiOn_cos.injOn hu ⟨le_rfl,pi_pos.le⟩ (hc.trans cos_zero.symm)
  rw [hu'] at h₂
  refine ⟨g,k ∘ φ,t ∘ φ,h₁,h₂,fun n => ⟨(hks _).1,?_⟩⟩
  simp only [Function.comp_apply,← hk]
  exact (ha _).1

lemma power_Z (g : SO3) (t : ℝ) (n : ℤ) :
    (g * Z t * g⁻¹)^n = g * Z (n*t) * g⁻¹ := by
  let f : Multiplicative ℝ →* SO3 := {
    toFun := fun u => Z (Multiplicative.toAdd u)
    map_one' := Z_zero
    map_mul' := fun _ _ => Z_add _ _
  }
  have he : (Z t)^n = Z (n*t) := by
    have hw := map_zpow f (Multiplicative.ofAdd t) n
    simpa [f, zsmul_eq_mul] using hw.symm
  rw [← MulAut.conj_apply, ← map_zpow, he, MulAut.conj_apply]

/-- Approximate an arbitrary angle by integer multiples of shrinking angles.
Passing to the limit keeps the resulting rotations in the closed subgroup. -/
theorem contains_circle (H : Subgroup SO3) (hH : IsClosed (H : Set SO3))
    (hi : (H : Set SO3).Infinite) :
    ∃ g : SO3, ∀ u : ℝ, g * Z u * g⁻¹ ∈ H := by
  obtain ⟨g,k,t,hg,ht,hh⟩ := shrinking_angles H hi
  refine ⟨g,fun u => ?_⟩
  let m := fun n => ⌊u / t n⌋
  have hlim : Tendsto (fun n => (m n : ℝ) * t n) atTop (𝓝 u) := by
    have he : Tendsto (fun n => u - t n) atTop (𝓝 u) := by
      simpa using tendsto_const_nhds (x := u) |>.sub ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le he tendsto_const_nhds ?_ ?_
    · intro n
      have hm : u < ((m n : ℝ)+1)*t n :=
        (div_lt_iff₀ (hh n).1).mp (Int.lt_floor_add_one _)
      linarith
    · intro n
      exact (le_div_iff₀ (hh n).1).mp (Int.floor_le _)
  apply hH.mem_of_tendsto ((hg.mul ((Z_cont.tendsto u).comp hlim)).mul hg.inv)
  refine Eventually.of_forall fun n => ?_
  have hz := H.zpow_mem (hh n).2 (m n)
  rw [power_Z] at hz
  exact hz

/-- A subgroup containing the vertical circle and a rotation taking the pole
off the axis is open, hence is the entire rotation group. -/
lemma off_axis (H : Subgroup SO3) (hz : ∀ t : ℝ, Z t ∈ H)
    {a : SO3} (ha : a ∈ H) (h : z a ^ 2 < 1) : H = ⊤ := by
  have hax : Axial H := fun _ hx p q => H.mul_mem (H.mul_mem (hz p) hx) (hz q)
  have hop : IsOpen (H : Set SO3) := by
    apply H.isOpen_of_mem_nhds (g := 1)
    have h₁ : 2*z a^2-1 < z 1 := by
      rw [show z 1 = 1 by rfl]
      linarith
    filter_upwards [(isOpen_lt continuous_const cont_z).mem_nhds h₁] with b hb
    obtain ⟨x,hx,y,hy,rfl⟩ := hax.cap ha (show b ∈ z ⁻¹' Icc (2*z a^2-1) 1 from
      ⟨le_of_lt hb, (z_mem b).2⟩)
    exact H.mul_mem hx hy
  have he : IsClopen (H : Set SO3) := ⟨H.isClosed_of_isOpen hop,hop⟩
  exact SetLike.coe_injective (he.eq_univ ⟨1,H.one_mem⟩)

lemma height_one {a : SO3} (ha : z a = 1) : ∃ u, a = Z u := by
  have h := norm_xyz a
  rw [ha] at h
  have hx : x a = 0 := by apply sq_eq_zero_iff.mp; nlinarith
  have hy : y a = 0 := by apply sq_eq_zero_iff.mp; nlinarith
  exact stab a hx hy ha

/-- An infinite closed proper subgroup preserves an unoriented axis. -/
theorem preserves_axis (H : Subgroup SO3) (hH : IsClosed (H : Set SO3))
    (hi : (H : Set SO3).Infinite) (hp : H ≠ ⊤) :
    ∃ g : SO3, (∀ u, g * Z u * g⁻¹ ∈ H) ∧
      ∀ a ∈ H, z (g⁻¹*a*g) ^ 2 = 1 := by
  obtain ⟨g,hg⟩ := contains_circle H hH hi
  let f := (MulAut.conj g).toMonoidHom
  let K := H.comap f
  have hne : K ≠ ⊤ := by
    intro hk
    apply hp
    refine top_unique fun a _ => ?_
    obtain ⟨b,rfl⟩ := (MulAut.conj g).surjective a
    exact (show b ∈ K by rw [hk]; exact Subgroup.mem_top _)
  refine ⟨g,hg,fun a ha => ?_⟩
  have ha' : g⁻¹*a*g ∈ K := by
    change g * (g⁻¹*a*g) * g⁻¹ ∈ H
    simpa [mul_assoc] using ha
  exact le_antisymm (by nlinarith [radial_sq (g⁻¹*a*g)])
    (le_of_not_gt fun h => hne (off_axis K hg ha' h))

/-- Every nontrivial proper closed connected subgroup is conjugate to the
circle of rotations around the vertical axis. -/
theorem connected_subgroup (H : Subgroup SO3) (hH : IsClosed (H : Set SO3))
    (hc : IsPreconnected (H : Set SO3)) (hn : (H : Set SO3).Nontrivial) (hp : H ≠ ⊤) :
    ∃ g : SO3, ∀ a : SO3, a ∈ H ↔ ∃ u : ℝ, a = g * Z u * g⁻¹ := by
  obtain ⟨g,hg,he⟩ := preserves_axis H hH (hc.infinite_of_nontrivial hn) hp
  let h := fun a => z (g⁻¹*a*g)
  have hh : Continuous h := cont_z.comp ((continuous_const.mul continuous_id).mul continuous_const)
  have h₁ : h 1 = 1 := by unfold h; rw [mul_one,inv_mul_cancel]; rfl
  refine ⟨g,fun a => ⟨fun ha => ?_,?_⟩⟩
  · have hz : h a = 1 := by
      have hw : h a ^ 2 = 1 := he a ha
      by_contra hne
      have hle : h a ≤ 0 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show h a^2 = 1^2 by linarith) with e|e
        · exact (hne e).elim
        · linarith
      obtain ⟨b,hb,he'⟩ := hc.intermediate_value ha H.one_mem hh.continuousOn
        (show (0:ℝ) ∈ Icc _ _ from ⟨hle,by linarith⟩)
      have hw' : h b^2 = 1 := he b hb
      rw [he'] at hw'
      norm_num at hw'
    obtain ⟨u,hu⟩ := height_one (a := g⁻¹*a*g) hz
    exact ⟨u,by rw [← hu]; simp [mul_assoc]⟩
  · rintro ⟨u,rfl⟩
    exact hg _

/-- No connectedness restriction is needed for this application. The
invariance subgroup can be any infinite closed subgroup, including a
disconnected one. -/
theorem sharp_subgroup (μ : Measure SO3) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {A : Set SO3} (hm : MeasurableSet A) (hs : μ.real A ≤ 1/8)
    (H : Subgroup SO3) (hH : IsClosed (H : Set SO3)) (hi : (H : Set SO3).Infinite)
    (h : ∀ a ∈ A, ∀ p ∈ H, ∀ q ∈ H, p*a*q ∈ A) :
    4 * μ.real A * (1 - μ.real A) ≤ μ.real (A*A) := by
  obtain ⟨g,hg⟩ := contains_circle H hH hi
  exact sharp_axial μ (g := g) (fun a ha p q => h a ha _ (hg p) _ (hg q)) hm hs

end Green78Caps

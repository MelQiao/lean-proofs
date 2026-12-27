module

public import MetricCover

/-!
# Escaping a perpendicular plane in SO(3)

If two rotation axes have each been moved by a definite small amount,
at least one of the four cross inner products is bounded away from zero.
This elementary three-dimensional argument replaces general quantitative
escape from subvarieties in the qualitative inverse theorem.
-/

@[expose] public section

open MeasureTheory Pointwise Set Topology Green78Compact Rotation Green78Caps Real

namespace Green78Cover

attribute [local instance] soTopologicalGroup soSecondCountable Rotation.soCompact

lemma uniform_positive {E : Type*} [TopologicalSpace E] {S : Set E} (hs : IsCompact S)
    {f : E → ℝ} (hf : Continuous f) (hp : ∀ x ∈ S, 0 < f x) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ x ∈ S, d ≤ f x := by
  rcases S.eq_empty_or_nonempty with rfl|hn
  · exact ⟨1,one_pos,le_rfl,by simp⟩
  obtain ⟨x,hx,h⟩ := hs.exists_isMinOn hn hf.continuousOn
  exact ⟨min 1 (f x),lt_min one_pos (hp x hx),min_le_left _ _,
    fun y hy => (min_le_right _ _).trans (h hy)⟩

lemma dot_z (a b : SO3) : z (a⁻¹*b) = x a*x b + y a*y b + z a*z b := by
  change (a.val.transpose*b.val) 2 2 = _
  simp [Matrix.mul_apply,Fin.sum_univ_three,x,y,z]

lemma orthogonal (a b c : SO3) (hb : z b = 0) (hc : z c = 0)
    (hab : z (a⁻¹*b) = 0) (hac : z (a⁻¹*c) = 0) :
    z a ^ 2 = 1 ∨ z (b⁻¹*c)^2 = 1 := by
  rw [dot_z,hb,mul_zero,add_zero] at hab
  rw [dot_z,hc,mul_zero,add_zero] at hac
  have hv := norm_xyz b
  have hw := norm_xyz c
  rw [hb] at hv
  rw [hc] at hw
  by_cases h : x b * y c - y b * x c = 0
  · right
    rw [dot_z,hb,zero_mul,add_zero]
    have he : (x b*x c + y b*y c)^2 + (x b*y c - y b*x c)^2 =
        (x b^2 + y b^2)*(x c^2 + y c^2) := by ring
    rw [h,show x b^2 + y b^2 = 1 by linarith,show x c^2 + y c^2 = 1 by linarith] at he
    linarith
  left
  have hx : x a = 0 := (mul_eq_zero.mp (show x a*(x b*y c - y b*x c) = 0 by
    linear_combination y c * hab - y b * hac)).resolve_right h
  have hy : y a = 0 := (mul_eq_zero.mp (show y a*(x b*y c - y b*x c) = 0 by
    linear_combination x b * hac - x c * hab)).resolve_right h
  simpa [hx,hy] using norm_xyz a

lemma uniform_direction {e : ℝ} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ a b c : SO3,
      z a ∈ Icc 0 (1-e) → z (b⁻¹*c) ∈ Icc 0 (1-e) →
      d ≤ |z b| ∨ d ≤ |z c| ∨ d ≤ |z (a⁻¹*b)| ∨ d ≤ |z (a⁻¹*c)| := by
  let S : Set (SO3 × SO3 × SO3) := {p | z p.1 ∈ Icc 0 (1-e) ∧
    z (p.2.1⁻¹*p.2.2) ∈ Icc 0 (1-e)}
  have hs : IsCompact S := ((isClosed_Icc.preimage (cont_z.comp continuous_fst)).inter
    (isClosed_Icc.preimage (cont_z.comp ((continuous_fst.comp continuous_snd).inv.mul
      (continuous_snd.comp continuous_snd))))).isCompact
  let f : SO3 × SO3 × SO3 → ℝ := fun p => max |z p.2.1| (max |z p.2.2|
    (max |z (p.1⁻¹*p.2.1)| |z (p.1⁻¹*p.2.2)|))
  have hf : Continuous f := by
    have h₁ : Continuous (fun p : SO3 × SO3 × SO3 => p.2.1) := continuous_fst.comp continuous_snd
    have h₂ : Continuous (fun p : SO3 × SO3 × SO3 => p.2.2) := continuous_snd.comp continuous_snd
    exact (cont_z.comp h₁).abs.max ((cont_z.comp h₂).abs.max
      ((cont_z.comp (continuous_fst.inv.mul h₁)).abs.max
        (cont_z.comp (continuous_fst.inv.mul h₂)).abs))
  have hp : ∀ p ∈ S, 0 < f p := by
    rintro ⟨a,b,c⟩ ⟨ha,hb⟩
    simp only [f,lt_max_iff,abs_pos]
    by_contra! h
    rcases orthogonal a b c h.1 h.2.1 h.2.2.1 h.2.2.2 with hw|hw
    · change z a ∈ Icc _ _ at ha
      nlinarith [ha.1,ha.2]
    · change z (b⁻¹*c) ∈ Icc _ _ at hb
      nlinarith [hb.1,hb.2]
  obtain ⟨d,hd,hd',hd''⟩ := uniform_positive hs hf hp
  exact ⟨d,hd,hd',fun a b c ha hb => by
    simpa only [f,le_max_iff] using hd'' (a,b,c) ⟨ha,hb⟩⟩

noncomputable def axis (g : SO3) := Subgroup.map (MulAut.conj g).toMonoidHom pole

lemma axis_properties (g : SO3) :
    IsClosed (axis g : Set SO3) ∧ IsPreconnected (axis g : Set SO3) ∧ axis g ≠ ⊤ := by
  have hc : Continuous (MulAut.conj g) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have he : (axis g : Set SO3) = (MulAut.conj g) '' (pole : Set SO3) := rfl
  rw [he]
  exact ⟨(pole_closed.isCompact.image hc).isClosed,
    (isPreconnected_range Z_cont).image _ hc.continuousOn,fun h => by
      have hm : (MulAut.conj g) (Y π) ∈ axis g := h.symm ▸ Subgroup.mem_top _
      rw [← SetLike.mem_coe,he] at hm
      obtain ⟨a,ha,he'⟩ := hm
      have hh : z a = 1 := by obtain ⟨x,rfl⟩ := ha; rfl
      rw [(MulAut.conj g).injective he',height_Y,cos_pi] at hh
      norm_num at hh⟩

lemma tube_radius {V : Set SO3} (ho : IsOpen V) (h1 : 1 ∈ V) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ g a : SO3,
      1-z (g⁻¹*a*g) < e → a ∈ (axis g : Set SO3)*V := by
  let S : Set (SO3 × SO3) := {p | p.2 ∉ (axis p.1 : Set SO3)*V}
  have hs : IsCompact S := by
    have he : Sᶜ = ⋃ t ∈ (pole : Set SO3),
        (fun p : SO3 × SO3 => (p.1*t*p.1⁻¹)⁻¹*p.2) ⁻¹' V := by
      ext p
      simp only [S,mem_compl_iff,mem_ofPred_eq,not_not,mem_iUnion₂,mem_preimage]
      constructor
      · rintro ⟨_,⟨t,ht,rfl⟩,v,hv,he⟩
        refine ⟨t,ht,?_⟩
        change p.1*t*p.1⁻¹*v = p.2 at he
        rwa [← he,inv_mul_cancel_left]
      · rintro ⟨t,ht,hv⟩
        exact mem_mul.mpr ⟨_,⟨t,ht,rfl⟩,_,hv,mul_inv_cancel_left _ _⟩
    refine (isOpen_compl_iff.mp ?_).isCompact
    rw [he]
    exact isOpen_iUnion fun t => isOpen_iUnion fun _ => ho.preimage
      (((continuous_fst.mul continuous_const).mul continuous_fst.inv).inv.mul continuous_snd)
  have hf : Continuous (fun p : SO3 × SO3 => 1-z (p.1⁻¹*p.2*p.1)) :=
    continuous_const.sub (cont_z.comp ((continuous_fst.inv.mul continuous_snd).mul continuous_fst))
  obtain ⟨e,hp,he,h⟩ := uniform_positive hs hf (by
    rintro ⟨g,a⟩ ha
    change 0 < 1-z (g⁻¹*a*g)
    apply sub_pos.mpr
    apply lt_of_le_of_ne (z_mem _).2
    intro h
    obtain ⟨t,ht⟩ := height_one h
    exact ha (mem_mul.mpr ⟨a,⟨_,⟨t,rfl⟩,by change g*Z t*g⁻¹ = a; rw [← ht]; simp [mul_assoc]⟩,
      1,h1,mul_one _⟩))
  exact ⟨e,hp,he,fun g a ha => by_contra fun hn => ha.not_ge (h (g,a) hn)⟩

lemma tiny_radius :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧ ∀ a ∈ ball r, ∀ g : SO3, 31/32 ≤ z (g⁻¹*a*g) := by
  let S : Set (SO3 × SO3) := {p | z (p.1⁻¹*p.2*p.1) ≤ 31/32}
  have hs : IsCompact S := (isClosed_le (cont_z.comp
    ((continuous_fst.inv.mul continuous_snd).mul continuous_fst)) continuous_const).isCompact
  obtain ⟨e,hp,he,h⟩ := uniform_positive hs (chord_cont.comp continuous_snd) (by
    rintro ⟨g,a⟩ ha
    refine lt_of_le_of_ne (chord_nonneg a) fun h => ?_
    have he := (chord_zero a).mp h.symm
    change z (g⁻¹*a*g) ≤ 31/32 at ha
    rw [he,mul_one,inv_mul_cancel,show z 1 = 1 from rfl] at ha
    norm_num at ha)
  refine ⟨e/2,by positivity,by linarith,fun a ha g => ?_⟩
  exact le_of_not_gt fun hn => (show chord a < e from
    lt_of_le_of_lt ha (by linarith)).not_ge (h (g,a) hn.le)

variable {L X V : Set SO3} {N : ℕ}

/-- Choose one representative in each nonempty fibre of a finite cover. -/
lemma fiber_cover {F : Finset SO3} {A B : Set SO3} (f : SO3 → SO3)
    (hc : ∀ x ∈ X, f x ∈ (F : Set SO3) * B)
    (he : ∀ x ∈ X, ∀ y ∈ X, (f x)⁻¹ * f y ∈ B⁻¹ * B → x⁻¹*y ∈ A) :
    Covered F.card X A := by
  classical
  have ht (a : SO3) : ∃ x : SO3, ∀ y ∈ X, f y ∈ a • B → y ∈ x • A := by
    by_cases h : ∃ x ∈ X, f x ∈ a • B
    · obtain ⟨x,hx,hx'⟩ := h
      refine ⟨x,fun y hy hy' => mem_smul_set_iff_inv_smul_mem.mpr (he x hx y hy ?_)⟩
      have h₁ := mem_smul_set_iff_inv_smul_mem.mp hx'
      have h₂ := mem_smul_set_iff_inv_smul_mem.mp hy'
      exact mem_mul.mpr ⟨_,inv_mem_inv.mpr h₁,_,h₂,by simp [mul_assoc]⟩
    · exact ⟨1,fun y hy h' => (h ⟨y,hy,h'⟩).elim⟩
  choose t ht using ht
  refine ⟨F.image t,Finset.card_image_le,fun y hy => ?_⟩
  obtain ⟨a,ha,b,hb,h⟩ := mem_mul.mp (hc y hy)
  exact smul_set_subset_mul (show t a ∈ (↑(F.image t) : Set SO3) from Finset.mem_image_of_mem _ ha)
    (ht a y hy (mem_smul_set.mpr ⟨b,hb,h⟩))

lemma localized {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ L : Set SO3, L⁻¹ = L → Covered N L (L^2 ∩ ball r) := by
  obtain ⟨_,F,_,hf⟩ := ball_global (show 0 < r/2 by positivity)
  refine ⟨F.card,fun L hi => fiber_cover id (fun x _ => hf (mem_univ x)) ?_⟩
  intro x hx y hy hxy
  have hxi := inv_mem_inv.mpr hx
  rw [hi] at hxi
  rw [sq]
  refine ⟨mul_mem_mul hxi hy,?_⟩
  change x⁻¹*y ∈ _ at hxy
  obtain ⟨a,ha,b,hb,he⟩ := mem_mul.mp hxy
  have ha' : chord a⁻¹ ≤ r/2 := mem_inv.mp ha
  have hb' : chord b ≤ r/2 := hb
  rw [chord_inv] at ha'
  change chord (x⁻¹*y) ≤ r
  rw [← he]
  linarith [chord_mul a b]

lemma z_inv (a : SO3) : z a⁻¹ = z a := rfl

/-- Two local escape rotations give four candidate conjugators. -/
lemma directions {e : ℝ} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ L : Set SO3, 1 ∈ L → L⁻¹ = L →
      (∀ g : SO3, ∃ x ∈ L^2, z (g⁻¹*x*g) ∈ Icc 0 (1-e)) →
      ∀ g h : SO3, ∃ x ∈ L^4, d ≤ |z ((x*g)⁻¹*h)| := by
  obtain ⟨d,hd,hd',hu⟩ := uniform_direction he
  refine ⟨d,hd,hd',fun L h1 hi h g k => ?_⟩
  obtain ⟨x,hx,hx'⟩ := h g
  obtain ⟨y,hy,hy'⟩ := h k
  have hz : z ((g⁻¹*k)⁻¹*(g⁻¹*(y*k))) ∈ Icc 0 (1-e) := by
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using
      (show z (k⁻¹*(y*k)) ∈ Icc 0 (1-e) from by rwa [← mul_assoc])
  have hx₁ : z (g⁻¹*(x*g)) ∈ Icc 0 (1-e) := by rwa [← mul_assoc]
  have hh := hu _ _ _ hx₁ hz
  have hyl := inv_mem_inv.mpr hy
  rw [← inv_pow,hi] at hyl
  have hx₄ := pow_subset_pow_right h1 (show 2 ≤ 4 by norm_num) hx
  have hy₄ := pow_subset_pow_right h1 (show 2 ≤ 4 by norm_num) hyl
  rcases hh with h|h|h|h
  · exact ⟨1,one_mem_pow h1,by simpa using h⟩
  · refine ⟨y⁻¹,hy₄,?_⟩
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using h
  · refine ⟨x,hx₄,?_⟩
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using h
  · refine ⟨y⁻¹*x,by simpa only [← pow_add] using mul_mem_mul hyl hx,?_⟩
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using h

end Green78Cover

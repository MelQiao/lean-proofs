module

public import AnnularGap

/-!
# A nearest-point argument at the gaps between exceptional scales

Unless the approximate subgroup is covered by axis tubes, one can shorten
the residual rotation by a definite proportion, using a single conjugate
of a short rotation or its inverse. This leads directly to a covering at
the next scale without iterating a discretised Lie algebra approximation.
-/

@[expose] public section

open MeasureTheory Pointwise Set Topology Green78Compact Rotation Green78Caps Real

namespace Green78Cover

attribute [local instance] soTopologicalGroup soSecondCountable Rotation.soCompact

variable {L : Set SO3} {K : ℕ} {d M R r : ℝ}

structure Spread (L : Set SO3) (d M R : ℝ) : Prop where
  dpos : 0 < d
  dle : d ≤ 1
  mle : 1 ≤ M
  scales : ∀ q : ℝ, 0 < q → q ≤ R → ∃ a ∈ L^2, q ≤ chord a ∧ chord a ≤ M*q
  directions : ∀ g h : SO3, ∃ x ∈ L^4, d ≤ |z ((x*g)⁻¹*h)|

lemma Spread.shrink (h : Spread L d M R) (hi : L⁻¹ = L)
    {a : SO3} (ha : 0 < chord a) (hs : chord a ≤ 1/2) (hr : chord a ≤ R) :
    ∃ b ∈ L^10, chord (b⁻¹*a) ≤ chord a - d*(d*chord a/(4*M))/8 := by
  have hd := h.dpos
  have hm : 0 < M := by linarith [h.mle]
  let q := d * chord a / (4*M)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ chord a := by
    unfold q
    apply (div_le_iff₀ (by positivity : 0 < 4*M)).mpr
    nlinarith [h.dle,h.mle]
  obtain ⟨b,hb,hb',hb''⟩ := h.scales q hq (hq'.trans hr)
  have he : 4*chord b ≤ d*chord a := by
    have he : 4*M*q = d*chord a := by unfold q; field_simp
    linarith
  obtain ⟨g,s,hsg,rfl⟩ := walk b
  obtain ⟨k,t,htk,rfl⟩ := walk a
  obtain ⟨x,hx,hz⟩ := h.directions g k
  have hconj : rot (x*g) s ∈ L^10 := by
    rw [← rot_conj]
    have hxi := inv_mem_inv.mpr hx
    rw [← inv_pow,hi] at hxi
    simpa only [← pow_add] using mul_mem_mul (mul_mem_mul hx hb) hxi
  have hconj' := inv_mem_inv.mpr hconj
  rw [← inv_pow,hi] at hconj'
  rw [chord_principal _ hsg,chord_principal _ htk] at he
  rw [chord_principal _ htk] at hs
  obtain ⟨v,hv,hv'⟩ := chord_descent hsg htk hs h.dle he hz
  refine ⟨v,?_,hv'.trans ?_⟩
  · simp only [mem_insert_iff,mem_singleton_iff] at hv
    rcases hv with rfl|rfl
    · exact hconj
    · exact hconj'
  · rw [chord_principal _ hsg] at hb'
    rw [chord_principal _ htk]
    unfold q at hb'
    rw [chord_principal _ htk] at hb'
    linarith [mul_le_mul_of_nonneg_left hb' hd.le]

/-- Distance to the nearest point of L². The same argument includes r = 0. -/
lemma Spread.nearest (h : Spread L d M R) (ha : Approximate L K) (hL : IsCompact L)
    (hR : R ≤ 1/2) {s : ℝ} (hs : s ≤ R) (hr : 0 ≤ r)
    (hreg : L^12 ∩ ball s ⊆ ball r * L^2) :
    ball (s/4) ⊆ ball ((32*M/d^2)*r) * L^2 := by
  have hd := h.dpos
  have hm : 0 < M := by linarith [h.mle]
  intro y hy
  change chord y ≤ s/4 at hy
  have hc : Continuous (fun x : SO3 => chord (x⁻¹*y)) :=
    chord_cont.comp (continuous_id.inv.mul continuous_const)
  obtain ⟨x,hx,hmin⟩ := (pow_compact hL 2).exists_isMinOn
    ⟨1,one_mem_pow ha.1⟩ hc.continuousOn
  have h₀ : chord (x⁻¹*y) ≤ chord y := by
    simpa using hmin (show (1:SO3) ∈ L^2 from one_mem_pow ha.1)
  refine mem_mul.mpr ⟨y*x⁻¹,?_,x,hx,inv_mul_cancel_right _ _⟩
  change chord (y*x⁻¹) ≤ _
  rw [chord_comm]
  by_contra! hbad
  have hp : 0 < chord (x⁻¹*y) := lt_of_le_of_lt (by positivity) hbad
  obtain ⟨b,hb,hb'⟩ := h.shrink ha.2.1 hp (by linarith) (by linarith)
  rw [← mul_assoc,← mul_inv_rev] at hb'
  have herr : r < d*(d*chord (x⁻¹*y)/(4*M))/8 := by
    field_simp at hbad ⊢
    linarith
  have hxy : x*b ∈ L^12 ∩ ball s := by
    refine ⟨by simpa only [← pow_add] using mul_mem_mul hx hb,?_⟩
    change chord (x*b) ≤ s
    have ht := chord_triangle 1 y (x*b)
    rw [inv_one,one_mul,one_mul,chord_symm y] at ht
    linarith
  obtain ⟨u,hu,w,hw,he⟩ := mem_mul.mp (hreg hxy)
  have he' : chord (w⁻¹*(x*b)) ≤ r := by
    rw [← he,← mul_assoc,chord_comm,← mul_assoc,mul_inv_cancel,one_mul]
    exact hu
  have hle : chord (x⁻¹*y) ≤ chord (w⁻¹*y) := hmin hw
  linarith [chord_triangle w (x*b) y]

/-- Each translate intersecting the ball of radius s contributes only the
distance of its closest point. A missing translate allows one to decrease
the count of exceptional scales. -/
lemma regular_radius (ha : Approximate L K) (hL : IsCompact L) :
    ∃ ρ : SO3 → ℝ, ∀ f, 0 ≤ ρ f ∧ ∀ z ∈ f • L,
      ρ f ≤ chord z ∧ z ∈ ball (ρ f) * L^2 := by
  have hn (f : SO3) : (f • L).Nonempty := ⟨f*1,mem_smul_set.mpr ⟨1,ha.1,rfl⟩⟩
  choose b hb hm using fun f => (hL.smul f).exists_isMinOn (hn f) chord_cont.continuousOn
  refine ⟨fun f => chord (b f),fun f => ⟨chord_nonneg _,fun z hz => ⟨hm f hz,?_⟩⟩⟩
  have h₁ := mem_smul_set_iff_inv_smul_mem.mp (hb f)
  have h₂ := mem_smul_set_iff_inv_smul_mem.mp hz
  have h₃ := inv_mem_inv.mpr h₁
  rw [ha.2.1] at h₃
  rw [sq]
  exact mem_mul.mpr ⟨b f,show chord (b f) ≤ _ from le_rfl,_,mul_mem_mul h₃ h₂,by simp [mul_assoc]⟩

/-- A cover by N translates gives at most N exceptional scales. Recurse on
their count, using one fixed covering cost at each step. -/
lemma Spread.cover_scales (h : Spread L d M R) (ha : Approximate L K)
    (hL : IsCompact L) (hR : R ≤ 1/2)
    {B C : ℕ} (hb : ∀ r s : ℝ, 0 < r → 0 < s → s ≤ 1/2 → s ≤ 8*r →
      Covered B (ball s) (ball r))
    (hc : ∀ r s : ℝ, 0 < r → 0 < s → s ≤ 1/2 → s ≤ (32*M/d^2)*r →
      Covered C (ball s) (ball r))
    (n : ℕ) (F : Finset SO3) (hn : F.card ≤ n) {s : ℝ} (hp : 0 < s) (hs : s ≤ R)
    (hf : ∀ z ∈ L^12, chord z < s → z ∈ (F : Set SO3)*L) :
    Covered ((B*(C+1)*K^2+1)^(n+1)) (ball s) L := by
  classical
  have hd := h.dpos
  have hm : 0 < M := by linarith [h.mle]
  let Q := 32*M/d^2
  have hq : 0 < Q := by unfold Q; positivity
  let P := B*(C+1)*K^2+1
  have hP : 1 ≤ P := Nat.le_add_left _ _
  have hsmall := hb (s/8) s (by positivity) hp (hs.trans hR) (by linarith)
  obtain ⟨ρ,hρ⟩ := regular_radius ha hL
  have hne : F.Nonempty := by
    obtain ⟨x,hx,_⟩ := mem_mul.mp (hf 1 (one_mem_pow ha.1)
      (by rwa [(chord_zero _).mpr rfl]))
    exact ⟨x,hx⟩
  obtain ⟨f,hf',hr⟩ := F.exists_max_image ρ hne
  have hn' : 0 < n := (Finset.card_pos.mpr hne).trans_le hn
  have hcard : (F.erase f).card ≤ n-1 := by rw [Finset.card_erase_of_mem hf']; omega
  have hremove (t : ℝ) (ht : t ≤ s) (ht' : t ≤ ρ f) :
      ∀ z ∈ L^12, chord z < t → z ∈ (↑(F.erase f) : Set SO3)*L := by
    intro z hz hz'
    obtain ⟨a,ha',b,hb',he⟩ := mem_mul.mp (hf z hz (hz'.trans_le ht))
    have haa := ((hρ a).2 z (mem_smul_set.mpr ⟨b,hb',he⟩)).1
    exact mem_mul.mpr ⟨a,Finset.mem_erase.mpr ⟨fun hh => by rw [hh] at haa; linarith,ha'⟩,b,hb',he⟩
  by_cases hr' : s ≤ ρ f
  · refine (h.cover_scales ha hL hR hb hc (n-1) _ hcard hp hs (hremove s le_rfl hr')).mono ?_
    exact Nat.pow_le_pow_right hP (by omega)
  have hreg : L^12 ∩ ball (s/2) ⊆ ball (ρ f)*L^2 := by
    rintro z ⟨hz,hz'⟩
    have hz'' : chord z ≤ s/2 := hz'
    obtain ⟨a,ha',b,hb',he⟩ := mem_mul.mp (hf z hz (by linarith))
    have he' := ((hρ a).2 z (mem_smul_set.mpr ⟨b,hb',he⟩)).2
    exact mul_subset_mul_right (ball_mono (hr a ha')) he'
  have hnear := h.nearest ha hL hR (show s/2 ≤ R by linarith) (hρ f).1 hreg
  rw [show s/2/4 = s/8 by ring] at hnear
  let t := min (s/8) (Q * ρ f)
  have hsub : ball (s/8) ⊆ ball t*L^2 := by
    unfold t
    rcases le_total (s/8) (Q*ρ f) with h₁|h₁
    · rw [min_eq_left h₁]
      exact fun x hx => mem_mul.mpr ⟨x,hx,1,one_mem_pow ha.1,mul_one _⟩
    · rw [min_eq_right h₁]
      exact hnear
  have hcov : Covered ((C+1)*P^n) (ball t) L := by
    rcases (hρ f).1.eq_or_lt with h₀|h₀
    · have hu : ball t ⊆ L := by
        intro x hx
        have hw : chord x ≤ Q*ρ f := le_trans hx (min_le_right _ _)
        rw [← h₀,mul_zero] at hw
        rw [(chord_zero x).mp (le_antisymm hw (chord_nonneg _))]
        exact ha.1
      exact (Covered.of_subset hu).mono (Nat.one_le_iff_ne_zero.mpr (by positivity))
    have hrec := h.cover_scales ha hL hR hb hc (n-1) _ hcard h₀ (le_of_not_ge hr' |>.trans hs)
      (hremove _ (le_of_not_ge hr') le_rfl)
    rw [Nat.sub_add_cancel hn'] at hrec
    have htc : t ≤ s/8 := min_le_left _ _
    exact ((hc (ρ f) t h₀ (by unfold t; positivity) (by linarith) (min_le_right _ _)).trans
      hrec).mono (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hnext := (hcov.mul (L^2)).restrict hsub
  rw [← pow_succ'] at hnext
  refine (hsmall.trans (hnext.trans (ha.covers 2))).mono ?_
  change B*((C+1)*P^n*K^2) ≤ P^(n+1)
  rw [pow_succ]
  calc
    _ = P^n*(B*(C+1)*K^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)
termination_by n
decreasing_by all_goals omega

end Green78Cover

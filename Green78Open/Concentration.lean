module

public import Nearest

/-!
# The approximate subgroup inverse theorem for SO(3)

A qualitative proof of the SO(3) case of Machado, arXiv:2401.14062,
Theorem 1.4, using chord lengths, two pairs of axes, and a nearest-point
argument. No positivity of the subgroup measure is needed.
-/

@[expose] public section

open MeasureTheory Pointwise Set Topology Green78Compact Rotation Green78Caps Real

namespace Green78Cover

attribute [local instance] soTopologicalGroup soSecondCountable Rotation.soCompact

variable (μ : Measure SO3) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- For fixed geometric parameters, a spread approximate subgroup has
a uniform positive lower bound on its measure. -/
lemma spread_threshold (K : ℕ) {d M R : ℝ} (hp : 0 < R) (hr : R ≤ 1/2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : Set SO3, IsCompact L → Approximate L K →
      Spread L d M R → δ ≤ μ.real L := by
  obtain ⟨B,hb⟩ := ball_scale 8
  obtain ⟨C,hc⟩ := ball_scale (32*M/d^2)
  obtain ⟨N,hn⟩ := ball_global hp
  let P := N*((B*(C+1)*K^2+1)^(K^11+1))
  refine ⟨1 / ((P:ℝ)+1),by positivity,fun L hL ha hsp => ?_⟩
  obtain ⟨F,hf,hcov⟩ := ha.covers 11
  have hh := hsp.cover_scales ha hL hr hb hc _ F hf hp le_rfl (fun _ h _ => hcov h)
  have hu : Covered P univ L := hn.trans hh
  have he := hu.mass μ
  rw [measureReal_def,measure_univ,ENNReal.toReal_one] at he
  apply (div_le_iff₀ (by positivity : 0 < (P:ℝ)+1)).mpr
  linarith [measureReal_nonneg (μ := μ) (s := L)]

/-- The number of translates is independent of the chosen tube width.
In particular the statement applies to finite approximate subgroups. -/
theorem concentration_axis (K : ℕ) (hk : 1 ≤ K) :
    ∃ N : ℕ, ∀ V : Set SO3, IsOpen V → 1 ∈ V → ∃ δ : ℝ, 0 < δ ∧
      ∀ L : Set SO3, IsCompact L → Approximate L K → μ.real L < δ →
        ∃ g : SO3, Covered N L ((axis g : Set SO3)*V) := by
  obtain ⟨r,hr,hr',hx⟩ := tiny_radius
  obtain ⟨N,hn⟩ := localized hr
  refine ⟨N*(K^7),fun V ho h1 => ?_⟩
  obtain ⟨e,he,he',hV⟩ := tube_radius ho h1
  obtain ⟨s,hs,_,hsmall⟩ := small_ball ho h1
  obtain ⟨d,hd,hd',hu⟩ := directions he
  let R := min s (1/2)
  obtain ⟨δ,hδ,h⟩ := spread_threshold μ K (d := d) (M := 2/e) (R := R)
    (by unfold R; positivity) (min_le_right _ _)
  refine ⟨δ,hδ,fun L hL ha hle => ?_⟩
  by_contra! hbad
  let X := L^2 ∩ ball r
  have hdif : Diffuse (K^7) V X :=
    fun g hg => hbad g ((hn L ha.2.1).trans hg)
  have hlocal (a : SO3) (h : a ∈ X) := hx a h.2
  have hrad (a : SO3) (h : a ∈ X) : chord a ≤ 1/2 := le_trans h.2 hr'
  apply hle.not_ge
  apply h L hL ha
  refine ⟨hd,hd',(le_div_iff₀ he).mpr (by linarith),?_,hu L ha.1 ha.2.1 ?_⟩
  · intro q hq hq'
    exact hdif.no_gap hk hL ha he he' hV inter_subset_left hrad hlocal hq
      (fun a h => hsmall a (h.trans_le (hq'.trans (min_le_left _ _))))
  · intro g
    obtain ⟨x,hx',hx''⟩ := hdif.escape (Nat.one_le_pow 7 K (by omega)) hV hlocal g
    exact ⟨x,hx'.1,hx''⟩

theorem concentration : Concentration μ := by
  obtain ⟨N,h⟩ := concentration_axis μ (128*8192^5) (by norm_num)
  refine ⟨N,fun V ho h1 => ?_⟩
  obtain ⟨δ,hδ,hv⟩ := h V ho h1
  refine ⟨δ,hδ,fun L hL ha _ hs => ?_⟩
  obtain ⟨g,F,hf,hcov⟩ := hv L hL ha hs
  obtain ⟨hc,hp,hn⟩ := axis_properties g
  exact ⟨axis g,F,hc,hp,hn,hf,hcov⟩

/-- The only remaining input is the local, dimension-three minimum inequality. -/
theorem green_of_local (hl : LocalGrowth μ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set SO3, IsOpen A →
      μ.real A < δ → (4 - ε) * μ.real A ≤ μ.real (A * A) :=
  green_of_geometry μ hl (concentration μ)

end Green78Cover

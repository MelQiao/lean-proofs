module

public import AxisTube

/-!
# Combining the local and inverse theorems for Green 78

The remaining hypotheses are special cases of Machado, arXiv:2401.14062,
Theorems 1.5 and 1.4. They are *inputs*, not axioms. The first only asks
for the minimum form of the local estimate. The second is required for
one fixed approximate subgroup constant. All other steps here use the
proved covering, subgroup classification, slicing and regrouping theorems.
-/

@[expose] public section

open MeasureTheory Pointwise Set Topology Green78Compact Rotation Green78Caps

namespace Green78Cover

attribute [local instance] soTopologicalGroup soSecondCountable Rotation.soCompact

variable (μ : Measure SO3) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- Local growth in a neighbourhood of the identity. -/
def LocalGrowth (μ : Measure SO3) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 3 →
    ∃ U : Set SO3, IsOpen U ∧ 1 ∈ U ∧ LocalBound μ U (8-ε)

/-- A uniform number of translates is allowed, independent of the neighbourhood V. -/
def Concentration (μ : Measure SO3) : Prop :=
  ∃ M : ℕ, ∀ V : Set SO3, IsOpen V → 1 ∈ V → ∃ δ : ℝ, 0 < δ ∧
    ∀ L : Set SO3, IsCompact L → Approximate L (128*8192^5) → 0 < μ.real L → μ.real L < δ →
      ∃ (H : Subgroup SO3) (D : Finset SO3), IsClosed (H : Set SO3) ∧
        IsPreconnected (H : Set SO3) ∧ H ≠ ⊤ ∧ D.card ≤ M ∧ L ⊆ (D : Set SO3)*((H : Set SO3)*V)

lemma conjugate_bound {U : Set SO3} {c : ℝ} (hl : LocalBound μ U c) (g : SO3) :
    LocalBound μ ((MulAut.conj g) '' U) c := by
  intro X Y hX hY hx hy
  have he (A : Set SO3) (hA : IsCompact A) : μ.real (A*{g}) = μ.real A := by
    rw [← real_inv μ (hA.mul isCompact_singleton),mul_inv_rev,inv_singleton,singleton_mul]
    change μ.real (g⁻¹ • A⁻¹) = _
    rw [real_smul,real_inv μ hA]
  have hs (A : Set SO3) (ha : A ⊆ (MulAut.conj g) '' U) : A*{g} ⊆ g • U := by
    rintro _ ⟨a,ha',_,rfl,rfl⟩
    obtain ⟨u,hu,rfl⟩ := ha ha'
    exact mem_smul_set.mpr ⟨u,hu,by simp [MulAut.conj_apply]⟩
  have hh := hl.translate (hX.mul isCompact_singleton) (hY.mul isCompact_singleton)
    (hs X hx) (hs Y hy)
  rw [he X hX,he Y hY,mul_inv_rev,inv_singleton,← mul_assoc,mul_assoc X,
    singleton_mul_singleton,mul_inv_cancel,show ({1} : Set SO3) = 1 from rfl,mul_one] at hh
  exact hh

lemma standard_axis (H : Subgroup SO3) (hh : IsClosed (H : Set SO3))
    (hc : IsPreconnected (H : Set SO3)) (hp : H ≠ ⊤) :
    ∃ g : SO3, (H : Set SO3) ⊆ (MulAut.conj g) '' (pole : Set SO3) := by
  by_cases hn : (H : Set SO3).Nontrivial
  · obtain ⟨g,hg⟩ := connected_subgroup H hh hc hn hp
    refine ⟨g,fun a ha => ?_⟩
    obtain ⟨t,ht⟩ := (hg a).mp ha
    exact ⟨Z t,⟨t,rfl⟩,ht.symm⟩
  refine ⟨1,fun a ha => ?_⟩
  have he : a = 1 := by
    by_contra h
    exact hn ⟨a,ha,1,H.one_mem,h⟩
  exact ⟨1,pole.one_mem,by rw [he,map_one]⟩

/-- Uniformity over the conjugate subgroups follows from compactness. -/
lemma uniform_tube {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] (pole : Subgroup G) (hK : IsCompact (pole : Set G))
    {S : Set G} (hS : (pole : Set G) ⊆ interior S) :
    ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧ ∀ g : G,
      (MulAut.conj g) '' (pole : Set G) * V ⊆ (MulAut.conj g) '' S := by
  obtain ⟨W,hW,hw⟩ := compact_open_separated_mul_right hK isOpen_interior hS
  let f : G × G → G := fun p => p.1⁻¹*p.2*p.1
  have hf : Continuous f := (continuous_fst.inv.mul continuous_snd).mul continuous_fst
  have hsub : univ ×ˢ ({1} : Set G) ⊆ f ⁻¹' interior W := by
    rintro ⟨x,y⟩ ⟨_,hy⟩
    change y = 1 at hy
    simpa [f,hy] using mem_interior_iff_mem_nhds.mpr hW
  obtain ⟨P,V,_,ho,hP,hV,hf'⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (isOpen_interior.preimage hf) hsub
  refine ⟨V,ho,hV rfl,fun g => ?_⟩
  rintro _ ⟨_,⟨a,ha,rfl⟩,v,hv,rfl⟩
  have hm : g⁻¹*v*g ∈ W := interior_subset (hf' (show (g,v) ∈ P ×ˢ V from ⟨hP trivial,hv⟩))
  refine ⟨_,interior_subset (hw (mul_mem_mul ha hm)),?_⟩
  simp [MulAut.conj_apply,mul_assoc]

theorem tube_cover_of_geometry (hl : LocalGrowth μ) (hi : Concentration μ)
    (ε : ℝ) (he : 0 < ε) (he' : ε < 3) :
    ∃ δ : ℝ, 0 < δ ∧ TubeCover μ (4-ε) δ := by
  obtain ⟨M,hM⟩ := hi
  obtain ⟨U,ho,h1,hlocal⟩ := hl ε he he'
  obtain ⟨T,hT,ht,hlt⟩ := pole_tube μ he he' ho h1 hlocal
  have hpow (n : ℕ) : (pole : Set SO3)^n ⊆ (pole : Set SO3) := by
    induction n with
    | zero => rw [pow_zero]; exact fun x hx => (mem_one.mp hx).symm ▸ pole.one_mem
    | succ n ih =>
      rw [pow_succ]
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact pole.mul_mem (ih hx) hy
  have hinv : (pole : Set SO3)⁻¹ = pole := by
    ext x
    exact pole.inv_mem_iff
  obtain ⟨S,hS,hsi,hs,hsp⟩ := symmetric_window pole_closed.isCompact hinv hT
    (5^(18432*M)) ((hpow _).trans ht)
  obtain ⟨V,hV,hv,hu⟩ := uniform_tube pole pole_closed.isCompact hs
  obtain ⟨δ,hδ,hin⟩ := hM V hV hv
  refine ⟨δ,hδ,?_⟩
  intro L hL happ hp hsmall
  obtain ⟨H,D,hh,hc,hp',hd,hcov⟩ := hin L hL happ hp hsmall
  obtain ⟨g,hg⟩ := standard_axis H hh hc hp'
  have hgc : Continuous (MulAut.conj g) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hone : (1:SO3) ∈ S := interior_subset (hs pole.one_mem)
  refine ⟨(MulAut.conj g) '' S,(MulAut.conj g) '' T,D,hS.image hgc,
    ⟨1,hone,map_one _⟩,by rw [← image_inv,hsi],
    hcov.trans (mul_subset_mul_left ((mul_subset_mul_right hg).trans (hu g))),
    ?_,conjugate_bound μ hlt g⟩
  rw [← image_pow]
  refine image_mono ((pow_subset_pow_right hone ?_).trans hsp)
  exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hd)

/-- Green 78 under the local growth and approximate subgroup concentration inputs. -/
theorem green_of_geometry (hl : LocalGrowth μ) (hi : Concentration μ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set SO3, IsOpen A →
      μ.real A < δ → (4 - ε) * μ.real A ≤ μ.real (A * A) :=
  green_of_tube_cover μ (tube_cover_of_geometry μ hl hi)

end Green78Cover

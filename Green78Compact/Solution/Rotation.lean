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

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# The rotation group and Euler angles

The definition of SO3 is adapted from Formal Conjectures,
`FormalConjectures/GreensOpenProblems/78.lean`. We derive compactness,
connectedness, and generation by conjugates of one circle of rotations
from an explicit decomposition into three rotations.
-/

@[expose] public section

open Matrix Set Real
namespace Green78Compact

abbrev SO3 := ↥(Matrix.specialOrthogonalGroup (Fin 3) ℝ)

theorem soSecondCountable : SecondCountableTopology SO3 := by
  let : SecondCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → ℝ))
  exact TopologicalSpace.secondCountableTopology_induced SO3 (Matrix (Fin 3) (Fin 3) ℝ) Subtype.val

theorem soTopologicalGroup : IsTopologicalGroup SO3 := by
  have h : Continuous (fun x : SO3 => x.val) := continuous_subtype_val
  let : ContinuousInv SO3 := ⟨continuous_induced_rng.mpr h.matrix_conjTranspose⟩
  exact IsTopologicalGroup.mk

attribute [local instance] soTopologicalGroup

namespace Rotation

noncomputable def Z (u : ℝ) : SO3 :=
  ⟨!![cos u, -sin u, 0; sin u, cos u, 0; 0, 0, 1], by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply,Fin.sum_univ_three] <;>
        linarith [sin_sq_add_cos_sq u]
    · simp [det_fin_three]
      linarith [sin_sq_add_cos_sq u]⟩

noncomputable def Y (u : ℝ) : SO3 :=
  ⟨!![cos u, 0, sin u; 0, 1, 0; -sin u, 0, cos u], by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply,Fin.sum_univ_three] <;>
        linarith [sin_sq_add_cos_sq u]
    · simp [det_fin_three]
      linarith [sin_sq_add_cos_sq u]⟩

theorem Z_cont : Continuous Z := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Z,continuous_cos,continuous_sin,continuous_const]

theorem Y_cont : Continuous Y := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Y,continuous_cos,continuous_sin,continuous_const]

theorem Z_zero : Z 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Z]

theorem Z_add (u v : ℝ) : Z (u + v) = Z u * Z v := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z,cos_add,sin_add] <;> ring

theorem reverse (u : ℝ) : Y π * Z u * (Y π)⁻¹ = Z (-u) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z,Y]

def P : SO3 :=
  ⟨!![0,1,0;0,0,1;1,0,0], by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three]
    · simp [det_fin_three]⟩

theorem conjugate (u : ℝ) : P * Z u * P⁻¹ = Y u := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P,Z,Y]

lemma period (u : ℝ) : ∃ v ∈ Icc 0 (2 * π), Z u = Z v ∧ Y u = Y v := by
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 2 * π) u 0
  rw [zero_add] at hn
  refine ⟨_,Ico_subset_Icc_self hn,?_,?_⟩
  · apply Subtype.ext
    simp [Z]
  · apply Subtype.ext
    simp [Y]

lemma unit_angle {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : ∃ a, cos a = x ∧ sin a = y := by
  let z : ℂ := ⟨x,y⟩
  have hz : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change x * x + y * y = 1
    simpa [sq] using h
  have hz' : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  exact ⟨z.arg, by simpa only [hz',one_mul] using z.norm_mul_cos_arg,
    by simpa only [hz',one_mul] using z.norm_mul_sin_arg⟩

lemma cols (M : SO3) (i j : Fin 3) :
    M.val 0 i * M.val 0 j + M.val 1 i * M.val 1 j + M.val 2 i * M.val 2 j =
      if i = j then 1 else 0 := by
  have hm : M.valᵀ * M.val = 1 := by
    rw [← mem_orthogonalGroup_iff']
    exact (mem_specialOrthogonalGroup_iff.mp M.prop).1
  simpa only [Matrix.mul_apply,Fin.sum_univ_three,transpose_apply,Matrix.one_apply]
    using congrArg (fun x => x i j) hm

lemma stab (M : SO3) (hx : M.val 0 2 = 0) (hy : M.val 1 2 = 0) (hz : M.val 2 2 = 1) :
    ∃ c, M = Z c := by
  have h0 : M.val 2 0 = 0 := by simpa [hx,hy,hz] using cols M 0 2
  have h1 : M.val 2 1 = 0 := by simpa [hx,hy,hz] using cols M 1 2
  have hd := (mem_specialOrthogonalGroup_iff.mp M.prop).2
  simp only [det_fin_three,hx,hy,hz,h0,h1,mul_zero,zero_mul,sub_zero,add_zero,mul_one] at hd
  have ha := cols M 0 0
  have hb := cols M 1 1
  simp [h0,h1] at ha hb
  have he : M.val 1 1 = M.val 0 0 := by
    nlinarith [sq_nonneg (M.val 0 1 + M.val 1 0)]
  have hf : M.val 0 1 = -M.val 1 0 := by
    nlinarith [sq_nonneg (M.val 1 1 - M.val 0 0)]
  obtain ⟨c,hc,hs⟩ := unit_angle (x := M.val 0 0) (y := M.val 1 0) (by nlinarith)
  refine ⟨c,Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Z,hc,hs,hx,hy,hz,h0,h1,he,hf]

lemma third_column (M : SO3) :
    ∃ a b, ∀ i : Fin 3, M.val i 2 = (Z a * Y b).val i 2 := by
  let z : ℂ := ⟨M.val 0 2,M.val 1 2⟩
  have hn : M.val 2 2 ^ 2 + ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change M.val 2 2 ^ 2 + (M.val 0 2 * M.val 0 2 + M.val 1 2 * M.val 1 2) = 1
    have hm := cols M 2 2
    simp only [↓reduceIte] at hm
    nlinarith
  obtain ⟨b,hc,hs⟩ := unit_angle hn
  refine ⟨z.arg,b,?_⟩
  intro i
  fin_cases i
  · simp [Z,Y,hs,mul_comm]; rfl
  · simp [Z,Y,hs,mul_comm]; rfl
  · simp [Z,Y,hc]

lemma euler (M : SO3) : ∃ a b c : ℝ, M = Z a * Y b * Z c := by
  obtain ⟨a,b,he⟩ := third_column M
  let N := Z a * Y b
  have hh (i : Fin 3) : (N⁻¹ * M).val i 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 := by
    have h' : (N⁻¹ * M).val i 2 = (N⁻¹ * N).val i 2 := by
      change ((N⁻¹).val * M.val) i 2 = ((N⁻¹).val * N.val) i 2
      simp only [Matrix.mul_apply, he, N]
    rw [h', inv_mul_cancel]
    rfl
  obtain ⟨c,hc⟩ := stab (N⁻¹ * M) (by simpa using hh 0) (by simpa using hh 1)
    (by simpa using hh 2)
  exact ⟨a,b,c, inv_mul_eq_iff_eq_mul.mp hc⟩

noncomputable def param (q : ℝ × ℝ × ℝ) := Z q.1 * Y q.2.1 * Z q.2.2

theorem param_cont : Continuous param :=
  ((Z_cont.comp continuous_fst).mul (Y_cont.comp continuous_snd.fst)).mul
    (Z_cont.comp continuous_snd.snd)

theorem soConnected : ConnectedSpace SO3 := by
  have hs : Function.Surjective param := by
    intro M
    obtain ⟨a,b,c,he⟩ := euler M
    exact ⟨(a,b,c),he.symm⟩
  exact hs.connectedSpace param_cont

theorem soCompact : CompactSpace SO3 := by
  let I := Icc (0 : ℝ) (2 * π)
  have hi : IsCompact I := isCompact_Icc
  have he : param '' (I ×ˢ I ×ˢ I) = univ := by
    apply eq_univ_of_forall
    intro M
    obtain ⟨a,b,c,h⟩ := euler M
    obtain ⟨u,hu,eu,_⟩ := period a
    obtain ⟨v,hv,_,ev⟩ := period b
    obtain ⟨w,hw,ew,_⟩ := period c
    exact ⟨(u,v,w), ⟨hu,hv,hw⟩, by simp only [param, h, eu, ev, ew]⟩
  exact isCompact_univ_iff.mp (he ▸ (hi.prod (hi.prod hi)).image param_cont)

end Rotation
end Green78Compact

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

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Erdős 593, the odd-cycle graph variant

The statement and definition of the chromatic cardinal are adapted from
google-deepmind/formal-conjectures at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63,
FormalConjectures/ErdosProblems/593.lean and
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean.

The graph result is attributed there to Erdős, Galvin and Hajnal (1975).
-/

@[expose] public section

open Cardinal SimpleGraph

namespace Erdos593Odd

universe u

/-- The infimum of the cardinalities of all palettes admitting a proper coloring. -/
noncomputable def chromaticCardinal {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : #C = κ), Nonempty (G.Coloring C)}

/-- A shift of increasing words of length `n + 1`. Only coordinates `0, …, n`
matter. The comparison also orients the edges for words of length one. -/
private def Shift {A : Type u} (n : ℕ) (x y : ℕ → A) : Prop :=
  WellOrderingRel (x 0) (y 0) ∧ ∀ i < n, x (i + 1) = y i

/-- For any prescribed palette, build increasing words for which every coloring
leaves a monochromatic shift. At the inductive step the new vertices are the
old shifts. Color each old vertex by the set of colors of its outgoing shifts. -/
private theorem large_shift (n : ℕ) (C : Type u) :
    ∃ (A V : Type u) (x : V → ℕ → A),
      (∀ v i j, i < j → j ≤ n → WellOrderingRel (x v i) (x v j)) ∧
      ∀ c : V → C, ∃ v w, Shift n (x v) (x w) ∧ c v = c w := by
  induction n generalizing C with
  | zero =>
    refine ⟨Set C, Set C, fun v _ => v, by intros; omega, ?_⟩
    intro c
    by_contra h
    apply Function.cantor_injective c
    intro v w hvw
    rcases trichotomous_of WellOrderingRel v w with hlt | heq | hgt
    · exact (h ⟨v, w, ⟨hlt, by intros; omega⟩, hvw⟩).elim
    · exact heq
    · exact (h ⟨w, v, ⟨hgt, by intros; omega⟩, hvw.symm⟩).elim
  | succ n ih =>
    obtain ⟨A, V, x, hx, hc⟩ := ih (Set C)
    let E := {e : V × V // Shift n (x e.1) (x e.2)}
    let y (e : E) (i : ℕ) := Nat.casesOn (motive := fun _ => A) i (x e.val.1 0) (x e.val.2)
    refine ⟨A, E, y, ?_, ?_⟩
    · intro e i j hij hj
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero =>
          cases j with
          | zero => exact e.property.1
          | succ j =>
            exact _root_.trans e.property.1 (hx e.val.2 0 (j + 1) (by omega) (by omega))
        | succ i => exact hx e.val.2 i j (by omega) (by omega)
    · intro c
      let out (v : V) : Set C := {a | ∃ e : E, e.val.1 = v ∧ c e = a}
      obtain ⟨v, w, hvw, heq⟩ := hc out
      let e : E := ⟨(v, w), hvw⟩
      have hmem : c e ∈ out w := heq ▸ (show c e ∈ out v from ⟨e, rfl, rfl⟩)
      obtain ⟨f, hf, hcol⟩ := hmem
      refine ⟨e, f, ⟨?_, ?_⟩, hcol.symm⟩
      · change WellOrderingRel (x v 0) (x f.val.1 0)
        rw [hf]
        exact hvw.1
      · intro i hi
        change x w i = y f i
        rw [← hf]
        cases i with
        | zero => rfl
        | succ i => exact f.property.2 i (by omega)

/-- Product with the complete graph on the desired palette. -/
private def host (U : Type u) {A V : Type u} (n : ℕ) (x : V → ℕ → A) :
    SimpleGraph (V × U) :=
  fromRel fun v w => Shift n (x v.1) (x w.1) ∧ v.2 ≠ w.2

/-- In a coloring with fewer than `#U` colors, two consecutive words have
identically colored fibers. Every two distinct positions in these fibers are
joined across them, forcing that common coloring to be injective. -/
private theorem chromatic_host (U : Type u) {A V : Type u} (n : ℕ) (x : V → ℕ → A)
    (hc : ∀ c : V → U → U, ∃ v w, Shift n (x v) (x w) ∧ c v = c w) :
    chromaticCardinal (host U n x) = #U := by
  have hcol : Nonempty ((host U n x).Coloring U) := by
    refine ⟨Coloring.mk Prod.snd ?_⟩
    intro v w h
    rcases h.2 with h | h
    · exact h.2
    · exact h.2.symm
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _) ⟨U, rfl, hcol⟩
  · refine le_csInf ⟨#U, U, rfl, hcol⟩ ?_
    rintro _ ⟨C, rfl, ⟨c⟩⟩
    by_contra! h
    obtain ⟨e⟩ := (Cardinal.le_def C U).mp h.le
    obtain ⟨v, w, hvw, heq⟩ := hc (fun v i => e (c (v, i)))
    apply h.not_ge
    apply Cardinal.mk_le_of_injective (f := fun i => c (v, i))
    intro i j hij
    by_contra hne
    have hadj : (host U n x).Adj (v, i) (w, j) :=
      ⟨fun h => hne (congrArg Prod.snd h), Or.inl ⟨hvw, hne⟩⟩
    exact c.valid hadj (hij.trans (e.injective (congrFun heq j)))

open scoped Fin.CommRing in
/-- Follow the middle letter of the initial word. Its position changes by one
at each step, so in `k` steps it stays inside a word of length `2 * k + 1`.
After an odd number of steps it cannot occupy its original position. -/
private theorem exclude_cycle {U A V : Type u} (k : ℕ) (hodd : Odd k) (hk : 3 ≤ k)
    (x : V → ℕ → A) (hx : ∀ v i j, i < j → j ≤ 2 * k → WellOrderingRel (x v i) (x v j)) :
    IsEmpty (cycleGraph k →g host U (2 * k) x) := by
  let _ : NeZero k := ⟨by omega⟩
  constructor
  intro f
  let v (t : ℕ) := (f (t : Fin k)).1
  have track (t : ℕ) (ht : t ≤ k) :
      ∃ j : ℕ, k ≤ j + t ∧ j ≤ k + t ∧ (j + t) % 2 = k % 2 ∧ x (v t) j = x (v 0) k := by
    induction t with
    | zero => exact ⟨k, by omega, by omega, rfl, rfl⟩
    | succ t ih =>
      obtain ⟨j, hj, hj', hp, heq⟩ := ih (by omega)
      have hadj : (cycleGraph k).Adj (t : Fin k) ((t + 1 : ℕ) : Fin k) := by
        apply cycleGraph_adj'.mpr
        right
        rw [Nat.cast_succ, add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      rcases (f.map_adj hadj).2 with h | h
      · have hstep : x (v t) (j - 1 + 1) = x (v (t + 1)) (j - 1) :=
          h.1.2 (j - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at hstep
        exact ⟨j - 1, by omega, by omega, by omega, hstep.symm.trans heq⟩
      · have hstep : x (v (t + 1)) (j + 1) = x (v t) j := h.1.2 j (by omega)
        exact ⟨j + 1, by omega, by omega, by omega, hstep.trans heq⟩
  obtain ⟨j, _, hj, hp, heq⟩ := track k le_rfl
  have hv : v k = v 0 := by simp [v, Fin.natCast_self]
  rw [hv] at heq
  have hkodd := Nat.odd_iff.mp hodd
  rcases lt_or_gt_of_ne (show j ≠ k by omega) with h | h
  · have hlt := hx (v 0) j k h (by omega)
    rw [heq] at hlt
    exact irrefl _ hlt
  · have hlt := hx (v 0) k j h (by omega)
    rw [heq] at hlt
    exact irrefl _ hlt

/-- For any odd `k ≥ 3` some graph of chromatic cardinal precisely ℵ₁ admits
no homomorphism from the cycle of length `k`. -/
theorem erdos_593.variants.graph_case_no_odd_cycle :
    ∀ k : ℕ, Odd k → 3 ≤ k →
      ∃ (V : Type u) (G : SimpleGraph V),
        chromaticCardinal G = ℵ_ 1 ∧
        IsEmpty (cycleGraph k →g G) := by
  intro k hodd hk
  let U := (ℵ_ 1 : Cardinal.{u}).out
  obtain ⟨A, V, x, hx, hc⟩ := large_shift (2 * k) (U → U)
  refine ⟨V × U, host U (2 * k) x, ?_, exclude_cycle k hodd hk x hx⟩
  exact (chromatic_host U _ x hc).trans (Cardinal.mk_out _)

end Erdos593Odd

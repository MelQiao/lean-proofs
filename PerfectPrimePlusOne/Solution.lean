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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Field.ZMod

/-!
# Perfect one-factorizations of complete graphs of order p + 1

We use the [GK construction](https://users.monash.edu.au/~iwanless/papers/P1FfamiliesJCTA.pdf#page=3)
of §1.1. See also [Wa97], Wallis, *One-factorizations*, Chapter 16 (1997).
Label the vertices by the residues modulo p and one extra point ∞. Colour a finite
edge by its endpoint sum and an edge from ∞ to x by 2x. Two reflections of distinct
colours compose to translation by a nonzero residue. This reaches all finite vertices
since p is prime. A reflection fixing its input needs no edge for reachability.

Definitions and statement adapted from google-deepmind/formal-conjectures,
FormalConjectures/Wikipedia/OneFactorization.lean at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63.
-/

@[expose] public section

open SimpleGraph

namespace PerfectPrimePlusOne

/-- A 1-factorization of the complete graph $K_m$: a colouring of its edges with $m - 1$ colours
such that edges with a common end have different colours. Each colour class is then a perfect
matching. -/
def IsOneFactorization {m : ℕ} (c : Sym2 (Fin m) → Fin (m - 1)) : Prop :=
  ∀ u v w, u ≠ v → u ≠ w → v ≠ w → c s(u, v) ≠ c s(u, w)

/-- A perfect 1-factorization of $K_m$: a 1-factorization in which the union of any two colour
classes is connected. The union of two perfect matchings is a disjoint union of even cycles, so
it is connected exactly when it is a Hamiltonian cycle. -/
def IsPerfectOneFactorization {m : ℕ} (c : Sym2 (Fin m) → Fin (m - 1)) : Prop :=
  IsOneFactorization c ∧
    ∀ i j, i ≠ j → (SimpleGraph.fromRel fun u v ↦ c s(u, v) = i ∨ c s(u, v) = j).Connected

variable {p : ℕ}

/-- The extra point is represented by `none`. Values on the diagonal are immaterial. -/
private def colour : Option (ZMod p) → Option (ZMod p) → ZMod p
  | none, none => 0
  | none, some x | some x, none => 2 * x
  | some x, some y => x + y

private lemma colour_comm (x y : Option (ZMod p)) : colour x y = colour y x := by
  cases x <;> cases y <;> simp [colour, add_comm]

variable [Fact p.Prime]

private lemma proper (htwo : (2 : ZMod p) ≠ 0) (x y z : Option (ZMod p))
    (hxy : x ≠ y) (hxz : x ≠ z) (h : colour x y = colour x z) : y = z := by
  cases x with
  | none => cases y <;> cases z <;> simp_all [colour, mul_right_inj' htwo]
  | some x => cases y <;> cases z <;> simp_all [colour, two_mul]

private lemma connected (htwo : (2 : ZMod p) ≠ 0) (a b : ZMod p) (hab : a ≠ b)
    (e : Fin (p + 1) ≃ Option (ZMod p)) (G : SimpleGraph (Fin (p + 1)))
    (edge : ∀ x y, colour x y = a ∨ colour x y = b → G.Reachable (e.symm x) (e.symm y)) :
    G.Connected := by
  let v := fun x : ZMod p ↦ e.symm (some x)
  have step (x : ZMod p) : G.Reachable (v x) (v (x + (b - a))) := by
    have ha : G.Reachable (v x) (v (a - x)) :=
      edge (some x) (some (a - x)) (.inl (add_sub_cancel x a))
    have hb : G.Reachable (v (a - x)) (v (b - (a - x))) :=
      edge (some (a - x)) (some (b - (a - x))) (.inr (add_sub_cancel _ _))
    rw [sub_sub_eq_add_sub, add_comm b x, add_sub_assoc] at hb
    exact ha.trans hb
  have iter (n : ℕ) : G.Reachable (v 0) (v (n * (b - a))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact ih.trans (step _)
  have finite (x : ZMod p) : G.Reachable (v 0) (v x) := by
    have h := iter (x / (b - a)).val
    rwa [ZMod.natCast_zmod_val, div_mul_cancel₀ x (sub_ne_zero.mpr hab.symm)] at h
  have allVertices (u : Fin (p + 1)) : G.Reachable (v 0) u := by
    obtain ⟨x, rfl⟩ := e.symm.surjective u
    cases x with
    | some y => exact finite y
    | none =>
      refine (finite (a / 2)).trans (edge (some (a / 2)) none (.inl ?_))
      exact mul_div_cancel₀ a htwo
  exact ⟨fun u w ↦ (allVertices u).symm.trans (allVertices w)⟩

/--
$K_{p+1}$ has a perfect 1-factorization for every odd prime $p$ [Wa97].
-/
theorem perfect_one_factorization_conjecture.variants.prime_add_one (p : ℕ) (hp : p.Prime)
    (hodd : Odd p) : ∃ c : Sym2 (Fin (p + 1)) → Fin (p + 1 - 1), IsPerfectOneFactorization c := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_prime Nat.prime_two]
    rw [Nat.odd_iff] at hodd
    exact fun h ↦ h.elim hp.ne_one (by omega)
  let e : Fin (p + 1) ≃ Option (ZMod p) :=
    Fintype.equivOfCardEq (by simp [ZMod.card])
  let f : ZMod p ≃ Fin (p + 1 - 1) :=
    Fintype.equivOfCardEq (by simp [ZMod.card])
  let c : Sym2 (Fin (p + 1)) → Fin (p + 1 - 1) :=
    Sym2.lift ⟨fun x y ↦ f (colour (e x) (e y)), fun x y ↦ congrArg f (colour_comm _ _)⟩
  refine ⟨c, ?_, ?_⟩
  · intro x y z hxy hxz hyz h
    exact hyz (e.injective (proper htwo _ _ _ (e.injective.ne hxy) (e.injective.ne hxz)
      (f.injective h)))
  · intro i j hij
    apply connected htwo (f.symm i) (f.symm j) (f.symm.injective.ne hij) e
    intro x y h
    by_cases he : e.symm x = e.symm y
    · rw [he]
    apply Adj.reachable
    rw [fromRel_adj]
    refine ⟨he, .inl ?_⟩
    change f (colour (e (e.symm x)) (e (e.symm y))) = i ∨
      f (colour (e (e.symm x)) (e (e.symm y))) = j
    simpa only [Equiv.apply_symm_apply, Equiv.eq_symm_apply] using h

end PerfectPrimePlusOne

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

public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

/-!
# Green 8, qualitative removal of Schur triples

The definitions and statement are adapted from FormalConjectures/GreensOpenProblems/8.lean
at google-deepmind/formal-conjectures revision d3dbc6f0a6e87ee69238d653b045db30ca5a6c63.
See B. Green, [Corollary 1.6](https://arxiv.org/abs/math/0310476).
-/

@[expose] public section

namespace Green8Qualitative

/-- The number of ordered triples $(x,y,z) \in A^3$ with $x+y=z$, including $x=y$. -/
def schurCount (A : Finset ℕ) : ℕ :=
  ((A.product A).filter (fun p ↦ p.1 + p.2 ∈ A)).card

/-- The minimum number of elements to delete from $A$ to leave a sum-free subset. -/
def minDeletions (A : Finset ℕ) : ℕ :=
  A.card - (A.powerset.filter (fun B ↦ schurCount B = 0)).sup Finset.card

/-- Every subset of $\{1,\dots,N\}$ with at most $\varepsilon N^2$ Schur triples can be made
sum-free by deleting at most $\eta N$ elements. -/
def RemovalBound (ε η : ℝ) : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (schurCount A : ℝ) ≤ ε * (N : ℝ) ^ 2 → (minDeletions A : ℝ) ≤ η * N

open Finset SimpleGraph TripartiteFromTriangles

private def pairs (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A.product A).filter fun p ↦ p.1 + p.2 ∈ A

private lemma mem_pairs {A : Finset ℕ} {x y : ℕ} :
    (x, y) ∈ pairs A ↔ (x ∈ A ∧ y ∈ A) ∧ x + y ∈ A := by
  simp [pairs]

private def Matching (S : Finset (ℕ × ℕ)) : Prop :=
  Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (S : Set (ℕ × ℕ)) ∧
    Set.InjOn (fun p : ℕ × ℕ ↦ p.1 + p.2) S

/-- In a maximal matching, deleting all three projections hits every solution. -/
private lemma exists_matching (A : Finset ℕ) :
    ∃ S ⊆ pairs A, Matching S ∧ minDeletions A ≤ 3 * #S := by
  classical
  let family := (pairs A).powerset.filter Matching
  obtain ⟨S, hS, hmax⟩ := exists_max_image family card
    ⟨∅, by simp [family, Matching]⟩
  obtain ⟨hsub, hmatch⟩ := mem_filter.mp hS
  replace hsub := mem_powerset.mp hsub
  refine ⟨S, hsub, hmatch, ?_⟩
  let D := S.image Prod.fst ∪ S.image Prod.snd ∪ S.image (fun p ↦ p.1 + p.2)
  have hfree : schurCount (A \ D) = 0 := by
    rw [schurCount, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨x, y⟩ hxy hz
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    obtain ⟨hx, hxd⟩ := mem_sdiff.mp hx
    obtain ⟨hy, hyd⟩ := mem_sdiff.mp hy
    obtain ⟨hz, hzd⟩ := mem_sdiff.mp hz
    have hx' : x ∉ S.image Prod.fst := fun h ↦ hxd (mem_union_left _ (mem_union_left _ h))
    have hy' : y ∉ S.image Prod.snd := fun h ↦ hyd (mem_union_left _ (mem_union_right _ h))
    have hz' : x + y ∉ S.image (fun p ↦ p.1 + p.2) := fun h ↦ hzd (mem_union_right _ h)
    have hnew : (x, y) ∉ S := fun h ↦ hx' (mem_image_of_mem _ h)
    have hin : insert (x, y) S ∈ family := by
      refine mem_filter.mpr ⟨mem_powerset.mpr
        (insert_subset (mem_pairs.mpr ⟨⟨hx, hy⟩, hz⟩) hsub), ?_⟩
      rw [Matching, coe_insert, Set.injOn_insert hnew, Set.injOn_insert hnew,
        Set.injOn_insert hnew]
      simp only [← coe_image, mem_coe]
      exact ⟨⟨hmatch.1, hx'⟩, ⟨hmatch.2.1, hy'⟩, hmatch.2.2, hz'⟩
    simpa [card_insert_of_notMem hnew] using hmax _ hin
  have hbound : #D ≤ 3 * #S := by
    calc
      _ ≤ #(S.image Prod.fst ∪ S.image Prod.snd) + #(S.image (fun p ↦ p.1 + p.2)) :=
        card_union_le _ _
      _ ≤ #(S.image Prod.fst) + #(S.image Prod.snd) + #S :=
        Nat.add_le_add (card_union_le _ _) card_image_le
      _ ≤ #S + #S + #S := Nat.add_le_add_right (Nat.add_le_add card_image_le card_image_le) _
      _ = _ := by omega
  have hsup : #(A \ D) ≤ (A.powerset.filter (fun B ↦ schurCount B = 0)).sup card :=
    le_sup (mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, hfree⟩)
  have := card_sdiff_add_card_inter A D
  have := card_le_card (inter_subset_right (s₁ := A) (s₂ := D))
  unfold minDeletions
  omega

variable {N : ℕ} {A : Finset ℕ} {S : Finset (ℕ × ℕ)}

/-- Translate each solution by every starting point below N, without reducing modulo N. -/
private def indices (N : ℕ) (S : Finset (ℕ × ℕ)) :
    Finset (Fin N × Fin (2 * N) × Fin (2 * N)) :=
  univ.filter fun ⟨a, b, c⟩ ↦
    a.val ≤ b.val ∧ b.val ≤ c.val ∧ (b.val - a.val, c.val - b.val) ∈ S

private lemma mem_indices {a : Fin N} {b c : Fin (2 * N)} :
    (a, b, c) ∈ indices N S ↔
      a.val ≤ b.val ∧ b.val ≤ c.val ∧ (b.val - a.val, c.val - b.val) ∈ S := by
  simp [indices]

private lemma card_indices (hA : A ⊆ Icc 1 N) (hS : S ⊆ pairs A) :
    #(indices N S) = N * #S := by
  conv_rhs => rw [← card_range N, ← card_product]
  refine card_bij (fun ⟨a, b, c⟩ _ ↦ (a.val, b.val - a.val, c.val - b.val)) ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ h
    exact mem_product.mpr ⟨mem_range.mpr a.isLt, (mem_indices.mp h).2.2⟩
  · rintro ⟨a, b, c⟩ h ⟨a', b', c'⟩ h' heq
    obtain ⟨hab, hbc, -⟩ := mem_indices.mp h
    obtain ⟨hab', hbc', -⟩ := mem_indices.mp h'
    simp only [Prod.mk.injEq] at heq ⊢
    exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨i, x, y⟩ h
    obtain ⟨hi, hxy⟩ := mem_product.mp h
    replace hi := mem_range.mp hi
    have hz := (mem_Icc.mp (hA (mem_pairs.mp (hS hxy)).2)).2
    refine ⟨(⟨i, hi⟩, ⟨i + x, by omega⟩, ⟨i + x + y, by omega⟩), ?_, ?_⟩
    · simp [mem_indices, hxy]
    · simp

private lemma explicit_disjoint (h : Matching S) : ExplicitDisjoint (indices N S) where
  inj₀ a b c a' h₁ h₂ := by
    obtain ⟨hab, _, hs⟩ := mem_indices.mp h₁
    obtain ⟨hab', _, hs'⟩ := mem_indices.mp h₂
    have := (Prod.mk.inj (h.2.1 hs hs' rfl)).1
    exact Fin.ext (by omega)
  inj₁ a b c b' h₁ h₂ := by
    obtain ⟨hab, hbc, hs⟩ := mem_indices.mp h₁
    obtain ⟨hab', hbc', hs'⟩ := mem_indices.mp h₂
    have := (Prod.mk.inj (h.2.2 hs hs' (by dsimp; omega))).1
    exact Fin.ext (by omega)
  inj₂ a b c c' h₁ h₂ := by
    obtain ⟨_, hbc, hs⟩ := mem_indices.mp h₁
    obtain ⟨_, hbc', hs'⟩ := mem_indices.mp h₂
    have := (Prod.mk.inj (h.1 hs hs' rfl)).2
    exact Fin.ext (by omega)

/-- Even a triangle assembled from different matching edges encodes a solution in A. -/
private lemma card_triangles_le (hA : A ⊆ Icc 1 N) (hS : S ⊆ pairs A) :
    #((graph (indices N S)).cliqueFinset 3) ≤ N * schurCount A := by
  calc
    _ ≤ #((indices N (pairs A)).map toTriangle) := by
      apply card_le_card
      intro t ht
      obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ :=
        SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp ht)
      obtain ⟨a, b, c, heq, hab, hac, hbc⟩ := graph_triple huv huw hvw
      refine mem_map.mpr ⟨(a, b, c), mem_indices.mpr ?_, heq⟩
      obtain ⟨c', hc'⟩ := Graph.in₀₁_iff.mp hab
      obtain ⟨b', hb'⟩ := Graph.in₀₂_iff.mp hac
      obtain ⟨a', ha'⟩ := Graph.in₁₂_iff.mp hbc
      obtain ⟨hab, _, hx⟩ := mem_indices.mp hc'
      obtain ⟨_, hbc, hy⟩ := mem_indices.mp ha'
      obtain ⟨hab', hbc', hz⟩ := mem_indices.mp hb'
      refine ⟨hab, hbc, mem_pairs.mpr ⟨⟨(mem_pairs.mp (hS hx)).1.1,
        (mem_pairs.mp (hS hy)).1.2⟩, ?_⟩⟩
      rw [show b.val - a.val + (c.val - b.val) =
        b'.val - a.val + (c.val - b'.val) by omega]
      exact (mem_pairs.mp (hS hz)).2
    _ = _ := by
      rw [card_map, card_indices hA (Subset.refl _)]
      rfl

/-- For every positive deletion tolerance, a sufficiently small density of Schur triples
suffices [Gr05, Corollary 1.6]. -/
theorem green_8.variants.qualitative :
    ∀ η > (0 : ℝ), ∃ ε > (0 : ℝ), RemovalBound ε η := by
  intro η hη
  -- A matching of size greater than ηN/3 gives more than (η/75)(5N)² edge-disjoint triangles.
  let δ := η / 75
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨triangleRemovalBound δ, triangleRemovalBound_pos hδ, ?_⟩
  intro N A hN hA hfew
  obtain ⟨S, hS, hmatch, hdel⟩ := exists_matching A
  by_contra! hlarge
  have hsize : η * N < 3 * (#S : ℝ) := hlarge.trans_le (by exact_mod_cast hdel)
  let : ExplicitDisjoint (indices N S) := explicit_disjoint hmatch
  have hfar : (graph (indices N S)).FarFromTriangleFree δ := by
    apply farFromTriangleFree
    rw [card_indices hA hS]
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    unfold δ
    linarith only [mul_lt_mul_of_pos_left hsize (by positivity : (0 : ℝ) < N)]
  have hmany := hfar.le_card_cliqueFinset
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hmany
  have hupper : (#((graph (indices N S)).cliqueFinset 3) : ℝ) ≤
      N * (schurCount A : ℝ) := by exact_mod_cast card_triangles_le hA hS
  have hpos : 0 < triangleRemovalBound δ * (N : ℝ) ^ 3 := by positivity
  linarith only [hmany.trans hupper, mul_le_mul_of_nonneg_left hfew
    (by positivity : (0 : ℝ) ≤ N), hpos]

end Green8Qualitative

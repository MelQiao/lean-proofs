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

public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Multiset.Fintype

/-!
# The Davenport constant of a product of two cyclic groups

Definitions and statement adapted from google-deepmind/formal-conjectures,
`FormalConjectures/Paper/DavenportConstantRankThree.lean`, revision
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`.

J. E. Olson, *A combinatorial problem on finite Abelian groups, II*,
J. Number Theory 1 (1969), 195–199.
[doi:10.1016/0022-314X(69)90037-7](https://doi.org/10.1016/0022-314X(69)90037-7)

The upper bound follows by induction on the first modulus. For a prime divisor `p` of
both moduli, Chevalley–Warning yields disjoint blocks whose sums vanish modulo `p`.
Apply the induction hypothesis to the block sums divided by `p`. The polynomial argument
uses the same support construction as Mathlib's Erdős–Ginzburg–Ziv proof.
-/

@[expose] public section

namespace DavenportRankTwo

/-- A sequence `s : List G` contains a nonempty zero-sum subsequence. -/
def HasNonemptyZeroSumSublist {G : Type*} [AddCommGroup G] (s : List G) : Prop :=
  ∃ t : List G, t.Sublist s ∧ t ≠ [] ∧ t.sum = 0

/-- The Davenport constant $\mathsf{D}(G)$ of an additive abelian group $G$: the least natural
number $d$ such that every list over $G$ of length at least $d$ has a nonempty zero-sum sublist. -/
noncomputable def davenportConstant (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {d : ℕ | ∀ s : List G, d ≤ s.length → HasNonemptyZeroSumSublist s}

open Finset MvPolynomial

variable {ι : Type*} {s : Finset ι} {p : ℕ}

/-- Pad by fewer than `n` zeroes so that an Erdős–Ginzburg–Ziv set must meet `s`. -/
private lemma cyclic {n : ℕ} (hn : 1 ≤ n) (a : ι → ℤ) (hs : n ≤ #s) :
    ∃ t ⊆ s, t.Nonempty ∧ (n : ℤ) ∣ ∑ i ∈ t, a i := by
  obtain ⟨t, ht, hc, hd⟩ := Int.erdos_ginzburg_ziv
    (s := s.disjSum (range (n - 1))) (n := n) (Sum.elim a (fun _ => 0))
    (by rw [card_disjSum, card_range]; omega)
  obtain ⟨hl, hr⟩ := subset_disjSum.mp ht
  refine ⟨t.toLeft, hl, card_pos.mp ?_, ?_⟩
  · have h := card_le_card hr
    rw [card_range] at h
    rw [← card_toLeft_add_card_toRight] at hc
    omega
  · rw [sum_sum_eq_sum_toLeft_add_sum_toRight] at hd
    simpa using hd

section Prime

variable [Fact p.Prime]

/-- Each congruence costs `p - 1` degrees. A nontrivial common root selects the indices
where the corresponding variable is nonzero. -/
private lemma prime_selection {δ : Type} [Fintype δ] (a : δ → ι → ℤ)
    (hs : Fintype.card δ * (p - 1) < #s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ j, (p : ℤ) ∣ ∑ i ∈ t, a j i := by
  classical
  let f (j : δ) : MvPolynomial s (ZMod p) :=
    ∑ i : s, (a j i : ZMod p) • X i ^ (p - 1)
  have hdeg : ∑ j, (f j).totalDegree < Fintype.card s := by
    calc
      _ ≤ ∑ _ : δ, (p - 1) := by
        refine sum_le_sum fun j _ => totalDegree_finsetSum_le fun i _ => ?_
        exact (totalDegree_smul_le ..).trans (totalDegree_X_pow ..).le
      _ < _ := by simpa using hs
  have hp := (Fact.out : p.Prime).one_lt
  let z : {x : s → ZMod p // ∀ j, eval x (f j) = 0} :=
    ⟨0, by simp [f, hp, tsub_eq_zero_iff_le]⟩
  have hdiv := char_dvd_card_solutions_of_fintype_sum_lt p hdeg
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card
    (hp.trans_le (Nat.le_of_dvd (@Fintype.card_pos _ _ ⟨z⟩) hdiv)) z
  refine ⟨({i : s | x.val i ≠ 0} : Finset _).map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · simp +contextual [subset_iff]
  · rw [← Subtype.coe_ne_coe, Function.ne_iff] at hx
    obtain ⟨i, hi⟩ := hx
    exact ⟨i.val, mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩⟩
  · intro j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, sum_map, Int.cast_sum]
    simpa [f, ZMod.pow_card_sub_one, sum_filter] using x.property j

/-- The prime two-dimensional bound. -/
private lemma prime_pair (a b : ι → ℤ) (hs : 2 * p - 1 ≤ #s) :
    ∃ t ⊆ s, t.Nonempty ∧ (p : ℤ) ∣ ∑ i ∈ t, a i ∧ (p : ℤ) ∣ ∑ i ∈ t, b i := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨t, ht, hn, hd⟩ := prime_selection (s := s) (p := p) (δ := Fin 2)
    (fun j => if j = 0 then a else b) (by rw [Fintype.card_fin]; omega)
  exact ⟨t, ht, hn, hd 0, hd 1⟩

/-- Add a congruence for the size of the chosen set. If it has size `2p`, split it into
two nonempty zero-sum sets and take a smaller one. -/
private lemma short_pair (a b : ι → ℤ) (hs : 3 * p - 2 ≤ #s) :
    ∃ t ⊆ s, t.Nonempty ∧ #t ≤ p ∧
      (p : ℤ) ∣ ∑ i ∈ t, a i ∧ (p : ℤ) ∣ ∑ i ∈ t, b i := by
  classical
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨s', hsub, hc⟩ := exists_subset_card_eq hs
  obtain ⟨t, ht, hn, hd⟩ := prime_selection (s := s') (p := p) (δ := Fin 3)
    (fun j => if j = 0 then a else if j = 1 then b else fun _ => 1)
    (by rw [Fintype.card_fin]; omega)
  have ha : (p : ℤ) ∣ ∑ i ∈ t, a i := hd 0
  have hb : (p : ℤ) ∣ ∑ i ∈ t, b i := hd 1
  have hsize : (p : ℤ) ∣ ∑ _i ∈ t, (1 : ℤ) := hd 2
  have hdiv : p ∣ #t := by simpa [Int.natCast_dvd_natCast] using hsize
  by_cases hsmall : #t ≤ p
  · exact ⟨t, ht.trans hsub, hn, hsmall, ha, hb⟩
  have hbound := card_le_card ht
  have htwo : #t - p = p := Nat.eq_of_dvd_of_lt_two_mul (by omega)
    (Nat.dvd_sub hdiv (dvd_refl p)) (by omega)
  obtain ⟨v, hv, hvc⟩ := exists_subset_card_eq (show 2 * p - 1 ≤ #t by omega)
  obtain ⟨u, hu, hun, hua, hub⟩ := prime_pair a b hvc.ge
  have hut := hu.trans hv
  by_cases hshort : #u ≤ p
  · exact ⟨u, hut.trans (ht.trans hsub), hun, hshort, hua, hub⟩
  have huc := card_le_card hu
  refine ⟨t \ u, sdiff_subset.trans (ht.trans hsub),
    sdiff_nonempty_of_card_lt_card (by omega), ?_, ?_, ?_⟩
  · rw [card_sdiff_of_subset hut]
    omega
  · rw [sum_sdiff_eq_sub hut]
    exact dvd_sub ha hua
  · rw [sum_sdiff_eq_sub hut]
    exact dvd_sub hb hub

/-- Remove short zero-sum blocks until only the last block remains to be found. For that
last step, the weaker bound `2p - 1` suffices. -/
private lemma blocks (a b : ι → ℤ) (k : ℕ) (hs : (k + 2) * p - 1 ≤ #s) :
    ∃ A : Finset (Finset ι), #A = k + 1 ∧ (A : Set (Finset ι)).Pairwise Disjoint ∧
      ∀ t ∈ A, t ⊆ s ∧ t.Nonempty ∧
        (p : ℤ) ∣ ∑ i ∈ t, a i ∧ (p : ℤ) ∣ ∑ i ∈ t, b i := by
  classical
  induction k generalizing s with
  | zero =>
    obtain ⟨t, ht, hn, ha, hb⟩ := prime_pair a b hs
    exact ⟨{t}, by simp, by simp, by simpa using And.intro ht ⟨hn, ha, hb⟩⟩
  | succ k ih =>
    have h := Nat.mul_le_mul_right p (show 3 ≤ k + 1 + 2 by omega)
    obtain ⟨t, ht, hn, hc, ha, hb⟩ := short_pair (p := p) (s := s) a b (by omega)
    have hrem : (k + 2) * p - 1 ≤ #(s \ t) := by
      rw [card_sdiff_of_subset ht]
      rw [Nat.succ_mul] at hs
      omega
    obtain ⟨A, hA, hd, hmem⟩ := ih hrem
    have hdisj (u) (hu : u ∈ A) : Disjoint t u :=
      disjoint_sdiff.mono_right (hmem u hu).1
    have hnew : t ∉ A := by
      intro hta
      obtain ⟨i, hi⟩ := hn
      exact disjoint_left.mp (hdisj t hta) hi hi
    refine ⟨insert t A, by rw [card_insert_of_notMem hnew, hA], ?_, ?_⟩
    · rw [coe_insert, Set.pairwise_insert_of_symm]
      exact ⟨hd, fun u hu _ => hdisj u hu⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨ht, hn, ha, hb⟩
      · exact ⟨(hmem u hu).1.trans sdiff_subset, (hmem u hu).2⟩

end Prime

/-- The sum on a union of disjoint blocks is `p` times the sum of the block quotients. -/
private lemma lift_blocks [DecidableEq ι] {A : Finset (Finset ι)}
    (hd : (A : Set (Finset ι)).Pairwise Disjoint) (a : ι → ℤ) {m : ℕ}
    (ha : ∀ t ∈ A, (p : ℤ) ∣ ∑ i ∈ t, a i)
    (hq : (m : ℤ) ∣ ∑ t ∈ A, (∑ i ∈ t, a i) / p) :
    ((p * m : ℕ) : ℤ) ∣ ∑ i ∈ A.biUnion id, a i := by
  simp only [sum_biUnion (t := id) hd, id_eq, Int.natCast_mul]
  rw [← Int.dvd_div_iff_mul_dvd (dvd_sum ha), Int.sum_div ha]
  exact hq

/-- Use integer lifts so that every block sum vanishing modulo `p` can be divided by `p`.
The resulting pairs have smaller moduli `m / p` and `n / p`. -/
private lemma select_pairs (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ∣ n)
    (a b : ι → ℤ) (hs : m + n - 1 ≤ #s) :
    ∃ t ⊆ s, t.Nonempty ∧ (m : ℤ) ∣ ∑ i ∈ t, a i ∧ (n : ℤ) ∣ ∑ i ∈ t, b i := by
  classical
  induction m using Nat.strong_induction_on generalizing n ι with
  | ind m ih =>
    by_cases h : m = 1
    · subst m
      obtain ⟨t, ht, hne, hb⟩ := cyclic hn b (s := s) (by omega)
      exact ⟨t, ht, hne, by simp, hb⟩
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd h
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨v, rfl⟩ := hpm.trans hmn
    obtain ⟨u, rfl⟩ := hpm
    have hu : 1 ≤ u := Nat.pos_of_mul_pos_left hm
    have hv : 1 ≤ v := Nat.pos_of_mul_pos_left hn
    have huv := Nat.dvd_of_mul_dvd_mul_left hp.pos hmn
    have hs' : (u + v - 2 + 2) * p - 1 ≤ #s := by
      rw [Nat.sub_add_cancel (by omega), mul_comm, mul_add]
      exact hs
    obtain ⟨A, hc, hd, hmem⟩ := blocks a b _ hs'
    obtain ⟨B, hB, hne, ha, hb⟩ := ih u (lt_mul_of_one_lt_left hu hp.one_lt) v hu hv huv
      (s := A) (fun t => (∑ i ∈ t, a i) / p) (fun t => (∑ i ∈ t, b i) / p) (by omega)
    refine ⟨B.biUnion id, biUnion_subset.mpr fun t ht => (hmem t (hB ht)).1, ?_, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hne
      exact biUnion_nonempty.mpr ⟨t, ht, (hmem t (hB ht)).2.1⟩
    · exact lift_blocks (hd.mono hB) a (fun t ht => (hmem t (hB ht)).2.2.1) ha
    · exact lift_blocks (hd.mono hB) b (fun t ht => (hmem t (hB ht)).2.2.2) hb

/-- Distinguish repeated terms by their occurrence numbers. Taking a submultiset and
recovering a sublist preserves both nonemptiness and the sum. -/
private lemma upper_bound {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ∣ n)
    (l : List (ZMod m × ZMod n)) (hl : m + n - 1 ≤ l.length) :
    HasNonemptyZeroSumSublist l := by
  classical
  obtain ⟨t, ht, hne, ha, hb⟩ := select_pairs m n hm hn hmn
    (s := (l : Multiset (ZMod m × ZMod n)).toEnumFinset)
    (fun i => i.1.1.cast) (fun i => i.1.2.cast) (by simpa using hl)
  have hle := Multiset.map_fst_le_of_subset_toEnumFinset ht
  rw [← Multiset.coe_toList (t.val.map Prod.fst)] at hle
  obtain ⟨u, hu, hsub⟩ := Multiset.coe_le.mp hle
  have heq := (Multiset.coe_eq_coe.mpr hu).trans (Multiset.coe_toList _)
  refine ⟨u, hsub, ?_, ?_⟩
  · have hcard := congrArg Multiset.card heq
    simp only [Multiset.coe_card, Multiset.card_map, card_val] at hcard
    exact List.length_pos_iff_ne_nil.mp (hcard.symm ▸ card_pos.mpr hne)
  · rw [← Multiset.sum_coe, heq, ← sum_eq_multiset_sum]
    apply Prod.ext
    · rw [Prod.fst_sum]
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha
    · rw [Prod.snd_sum]
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb

/-- Each coordinate counts the number of selected copies of one of the generators.
The available counts are strictly smaller than the respective moduli. -/
private lemma lower_bound {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ HasNonemptyZeroSumSublist
      (List.replicate (m - 1) (1, 0) ++ List.replicate (n - 1) (0, 1) :
        List (ZMod m × ZMod n)) := by
  rintro ⟨t, ht, hne, hsum⟩
  obtain ⟨u, v, rfl, hu, hv⟩ := List.sublist_append_iff.mp ht
  obtain ⟨i, hi, rfl⟩ := List.sublist_replicate_iff.mp hu
  obtain ⟨j, hj, rfl⟩ := List.sublist_replicate_iff.mp hv
  rw [List.sum_append, List.sum_replicate, List.sum_replicate] at hsum
  have hmi : m ∣ i := (ZMod.natCast_eq_zero_iff i m).mp (by
    simpa [Prod.smul_mk, nsmul_eq_mul] using congrArg Prod.fst hsum)
  have hnj : n ∣ j := (ZMod.natCast_eq_zero_iff j n).mp (by
    simpa [Prod.smul_mk, nsmul_eq_mul] using congrArg Prod.snd hsum)
  apply hne
  rw [Nat.eq_zero_of_dvd_of_lt hmi (by omega), Nat.eq_zero_of_dvd_of_lt hnj (by omega)]
  rfl

/--
**Olson's theorem for rank-two finite abelian groups** (Olson 1969).

For all positive integers $n_1, n_2 \ge 1$ with $n_1 \mid n_2$,
$$
  \mathsf{D}(\mathbb{Z}/n_1\mathbb{Z} \times \mathbb{Z}/n_2\mathbb{Z}) = n_1 + n_2 - 1.
$$
-/
theorem davenport_constant_rank_three.variants.rank_two (n₁ n₂ : ℕ)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (h12 : n₁ ∣ n₂) :
    davenportConstant (ZMod n₁ × ZMod n₂) = n₁ + n₂ - 1 := by
  have h := upper_bound hn₁ hn₂ h12
  rw [davenportConstant]
  refine le_antisymm (Nat.sInf_le h) (le_csInf ⟨_, h⟩ fun d hd => ?_)
  by_contra! hlt
  exact lower_bound hn₁ hn₂ (hd _ (by simp; omega))

end DavenportRankTwo
